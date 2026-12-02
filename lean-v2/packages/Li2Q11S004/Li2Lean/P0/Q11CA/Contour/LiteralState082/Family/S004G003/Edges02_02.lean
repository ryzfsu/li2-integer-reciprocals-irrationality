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
def q11EdgeS004G003082P02U : Rat := ((371557185890561736709 : Rat) / 214953574453150205000)
def q11EdgeS004G003082P02LogArgument : Rat := ((153738350344866447721814615220150238150681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082P02AtanArgument : Rat := ((371557185890561736709 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082P02U_exact : q11EdgeS004G003082X - pinnedEdge 2 = q11EdgeS004G003082P02U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (16 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (371557185890561736709 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 2) = N3.frac (371557185890561736709) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P02U = N3.frac (371557185890561736709) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (371557185890561736709 : Int) * 214953574453150205000 = (371557185890561736709 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 2) = q11EdgeS004G003082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P02LogArgument_exact : q11EdgeS004G003082P02U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P02LogArgument := by
  have hBridge1 : q11EdgeS004G003082P02U = N3.frac (371557185890561736709) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (371557185890561736709 : Int) * (371557185890561736709 : Int) * (46205039170185988452510448291542025000000 : Int) = (138054742386913449713714615220150238150681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082P02U * q11EdgeS004G003082P02U) = N3.frac (138054742386913449713714615220150238150681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02U ^ 2) = (q11EdgeS004G003082P02U * q11EdgeS004G003082P02U) := pow_two q11EdgeS004G003082P02U
  have hBridge8 : (q11EdgeS004G003082P02U ^ 2) = N3.frac (138054742386913449713714615220150238150681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((138054742386913449713714615220150238150681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (153738350344866447721814615220150238150681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P02U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (153738350344866447721814615220150238150681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P02LogArgument = N3.frac (153738350344866447721814615220150238150681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153738350344866447721814615220150238150681 : Int) * 46205039170185988452510448291542025000000 = (153738350344866447721814615220150238150681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P02U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P02AtanArgument_exact : q11EdgeS004G003082P02U / q11EdgeS004G003082Y = q11EdgeS004G003082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P02U = N3.frac (371557185890561736709) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (371557185890561736709 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (371557185890561736709 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P02U / q11EdgeS004G003082Y) = N3.frac (371557185890561736709) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P02AtanArgument = N3.frac (371557185890561736709) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (371557185890561736709 : Int) * 125234212410000000000 = (371557185890561736709 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P02U / q11EdgeS004G003082Y) = q11EdgeS004G003082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P02LogK : Int := 2
def q11EdgeS004G003082P02LogDown : Rat := ((914603184387 : Rat) / 1099511627776)
def q11EdgeS004G003082P02LogUp : Rat := ((228650796097 : Rat) / 274877906944)
def q11EdgeS004G003082P02LogY : Rat := ((-184908443389 : Rat) / 2014114812163)
theorem q11EdgeS004G003082P02LogK_exact : logRed q11EdgeS004G003082P02LogArgument = q11EdgeS004G003082P02LogK := by
  have hBridge1 : q11EdgeS004G003082P02LogArgument = N3.frac (153738350344866447721814615220150238150681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6450264434261519161456865335883912839721 : Int) * 153738350344866447721814615220150238150681 + (-21462010014946547672312009946083782275928 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P02LogArgument.num = (153738350344866447721814615220150238150681 : Int) ∧ q11EdgeS004G003082P02LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (6450264434261519161456865335883912839721) (-21462010014946547672312009946083782275928) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 153738350344866447721814615220150238150681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (153738350344866447721814615220150238150681 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 153738350344866447721814615220150238150681 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92410078340371976905020896583084050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153738350344866447721814615220150238150681 : Int) * 1 * (92410078340371976905020896583084050000000 : Int) = (153738350344866447721814615220150238150681 : Int) * 46205039170185988452510448291542025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P02LogArgument / pow2z (1 : Int)) = N3.frac (153738350344866447721814615220150238150681) (92410078340371976905020896583084050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (92410078340371976905020896583084050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92410078340371976905020896583084049999999 rfl
  have hInt41 : (4 : Int) * 92410078340371976905020896583084050000000 < (153738350344866447721814615220150238150681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91574737673111435545360259328114514452042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 153738350344866447721814615220150238150681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082P02LogArgument (1) he hBridge42
theorem q11EdgeS004G003082P02LogDown_exact : rdn (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK) = q11EdgeS004G003082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogArgument = N3.frac (153738350344866447721814615220150238150681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153738350344866447721814615220150238150681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (153738350344866447721814615220150238150681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK) = N3.frac (153738350344866447721814615220150238150681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (184820156680743953810041793166168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (914603184387 : Int) * 184820156680743953810041793166168100000000 ≤ (153738350344866447721814615220150238150681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168386621078129077881533649791867572915456 rfl
  have hInt18 : (153738350344866447721814615220150238150681 : Int) * 1099511627776 < ((914603184387 : Int)+1) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16433535602614875928508143374300527084543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK)) = N3.frac (914603184387) 1099511627776 := root129_rdn_cert (914603184387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P02LogDown = N3.frac (914603184387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (914603184387 : Int) * 1099511627776 = (914603184387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK)) = q11EdgeS004G003082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P02LogUp_exact : rup (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK) = q11EdgeS004G003082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogArgument = N3.frac (153738350344866447721814615220150238150681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153738350344866447721814615220150238150681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (153738350344866447721814615220150238150681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK) = N3.frac (153738350344866447721814615220150238150681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (184820156680743953810041793166168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((914603184388 : Int)-1) * 184820156680743953810041793166168100000000 < (153738350344866447721814615220150238150681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168386621078129077881533649791867572915455 rfl
  have hInt18 : (153738350344866447721814615220150238150681 : Int) * 1099511627776 ≤ (914603184388 : Int) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16433535602614875928508143374300527084544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK)) = N3.frac (914603184388) 1099511627776 := root129_rup_cert (914603184388 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P02LogUp = N3.frac (228650796097) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (914603184388 : Int) * 274877906944 = (228650796097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P02LogArgument / pow2z q11EdgeS004G003082P02LogK)) = q11EdgeS004G003082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P02LogY_exact : logCoordinate q11EdgeS004G003082P02LogDown = q11EdgeS004G003082P02LogY := by
  have hBridge1 : q11EdgeS004G003082P02LogDown = N3.frac (914603184387) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((914603184387 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-184908443389 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P02LogDown - (1 : Rat)) = N3.frac (-184908443389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((914603184387 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2014114812163 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P02LogDown + (1 : Rat)) = N3.frac (2014114812163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-184908443389 : Int) * 1099511627776 * (2014114812163 : Int) = (-184908443389 : Int) * 1099511627776 * (2014114812163 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P02LogDown - (1 : Rat)) / (q11EdgeS004G003082P02LogDown + (1 : Rat))) = N3.frac (-184908443389) (2014114812163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P02LogDown = ((q11EdgeS004G003082P02LogDown - (1 : Rat)) / (q11EdgeS004G003082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P02LogDown = N3.frac (-184908443389) (2014114812163) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt23 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-184908443389 : Int) * 2014114812163 = (-184908443389 : Int) * 2014114812163 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P02LogDown = q11EdgeS004G003082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P02LogH0 : Rat := ((3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332 : Rat) / 3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785)
def q11EdgeS004G003082P02LogH1 : Rat := ((314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307 : Rat) / 938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265)
def q11EdgeS004G003082P02LogH2 : Rat := ((46543867376304247994075116120568668631743590605312332415438528551659585519712 : Rat) / 231317547459976937582460121096857715552491255648659755538805658635255631441185)
def q11EdgeS004G003082P02LogH3 : Rat := ((1639945005209700395635128439803963543566369518804895 : Rat) / 11404339250925093615286351504226740699496005976258373)
def q11EdgeS004G003082P02LogH4 : Rat := ((44930963434247251660372148 : Rat) / 401609189180865280501118331)
def q11EdgeS004G003082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P02LogP1 : Rat := ((34191132436543017805321 : Rat) / 4056658476574396772738569)
def q11EdgeS004G003082P02LogP2 : Rat := ((1169033537293224081489967621320807635455913041 : Rat) / 16456477995562905649763854984454171283544020167761)
def q11EdgeS004G003082P02LogP3 : Rat := ((39970580496352975561415551093506579383762107793606987200776043091161 : Rat) / 66758310955260299446597437545990682699131675511878717327216640298775074009)
def q11EdgeS004G003082P02LogP4 : Rat := ((1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681 : Rat) / 270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121)
def q11EdgeS004G003082P02LogP5 : Rat := ((46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601 : Rat) / 1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849)
def q11EdgeS004G003082P02LogP6 : Rat := ((1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921 : Rat) / 4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081)
theorem q11EdgeS004G003082P02LogH6_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 6 0 = q11EdgeS004G003082P02LogH6 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P02LogH5_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 5 1 = q11EdgeS004G003082P02LogH5 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34191132436543017805321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4056658476574396772738569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH6)) = q11EdgeS004G003082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 5 0 q11EdgeS004G003082P02LogH6 q11EdgeS004G003082P02LogH5 q11EdgeS004G003082P02LogH6_exact hBridge32
theorem q11EdgeS004G003082P02LogH4_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 4 2 = q11EdgeS004G003082P02LogH4 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH4 = N3.frac (44930963434247251660372148) (401609189180865280501118331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44623243242318364500124259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34191132436543017805321 : Int) * (1 : Int) * (44623243242318364500124259 : Int) = (34191132436543017805321 : Int) * 4056658476574396772738569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH5) = N3.frac (34191132436543017805321) (44623243242318364500124259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44623243242318364500124259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (401609189180865280501118331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44623243242318364500124259 + (34191132436543017805321 : Int) * 9) * (401609189180865280501118331 : Int) = (44930963434247251660372148 : Int) * 9 * 44623243242318364500124259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH5)) = N3.frac (44930963434247251660372148) (401609189180865280501118331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401609189180865280501118331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (401609189180865280501118331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44930963434247251660372148 : Int) * 401609189180865280501118331 = (44930963434247251660372148 : Int) * 401609189180865280501118331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH5)) = q11EdgeS004G003082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 4 1 q11EdgeS004G003082P02LogH5 q11EdgeS004G003082P02LogH4 q11EdgeS004G003082P02LogH5_exact hBridge32
theorem q11EdgeS004G003082P02LogH3_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 3 3 = q11EdgeS004G003082P02LogH3 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH3 = N3.frac (1639945005209700395635128439803963543566369518804895) (11404339250925093615286351504226740699496005976258373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P02LogH4 = N3.frac (44930963434247251660372148) (401609189180865280501118331) := rfl
  have hInt19 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (401609189180865280501118331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1629191321560727659326621643460962957070857996608339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34191132436543017805321 : Int) * (44930963434247251660372148 : Int) * (1629191321560727659326621643460962957070857996608339 : Int) = (1536240521281819472643828049000083785073074599508 : Int) * 4056658476574396772738569 * 401609189180865280501118331 := rfl
  have hBridge23 : ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH4) = N3.frac (1536240521281819472643828049000083785073074599508) (1629191321560727659326621643460962957070857996608339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1629191321560727659326621643460962957070857996608339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11404339250925093615286351504226740699496005976258373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1629191321560727659326621643460962957070857996608339 + (1536240521281819472643828049000083785073074599508 : Int) * 7) * (11404339250925093615286351504226740699496005976258373 : Int) = (1639945005209700395635128439803963543566369518804895 : Int) * 7 * 1629191321560727659326621643460962957070857996608339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH4)) = N3.frac (1639945005209700395635128439803963543566369518804895) (11404339250925093615286351504226740699496005976258373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11404339250925093615286351504226740699496005976258373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11404339250925093615286351504226740699496005976258373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1639945005209700395635128439803963543566369518804895 : Int) * 11404339250925093615286351504226740699496005976258373 = (1639945005209700395635128439803963543566369518804895 : Int) * 11404339250925093615286351504226740699496005976258373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH4)) = q11EdgeS004G003082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 3 2 q11EdgeS004G003082P02LogH4 q11EdgeS004G003082P02LogH3 q11EdgeS004G003082P02LogH4_exact hBridge32
theorem q11EdgeS004G003082P02LogH2_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 2 4 = q11EdgeS004G003082P02LogH2 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH2 = N3.frac (46543867376304247994075116120568668631743590605312332415438528551659585519712) (231317547459976937582460121096857715552491255648659755538805658635255631441185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P02LogH3 = N3.frac (1639945005209700395635128439803963543566369518804895) (11404339250925093615286351504226740699496005976258373) := rfl
  have hInt19 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11404339250925093615286351504226740699496005976258373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46263509491995387516492024219371543110498251129731951107761131727051126288237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34191132436543017805321 : Int) * (1639945005209700395635128439803963543566369518804895 : Int) * (46263509491995387516492024219371543110498251129731951107761131727051126288237 : Int) = (56071576861772095516618380239425104249067895116076261535479364921691846295 : Int) * 4056658476574396772738569 * 11404339250925093615286351504226740699496005976258373 := rfl
  have hBridge23 : ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH3) = N3.frac (56071576861772095516618380239425104249067895116076261535479364921691846295) (46263509491995387516492024219371543110498251129731951107761131727051126288237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46263509491995387516492024219371543110498251129731951107761131727051126288237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231317547459976937582460121096857715552491255648659755538805658635255631441185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46263509491995387516492024219371543110498251129731951107761131727051126288237 + (56071576861772095516618380239425104249067895116076261535479364921691846295 : Int) * 5) * (231317547459976937582460121096857715552491255648659755538805658635255631441185 : Int) = (46543867376304247994075116120568668631743590605312332415438528551659585519712 : Int) * 5 * 46263509491995387516492024219371543110498251129731951107761131727051126288237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH3)) = N3.frac (46543867376304247994075116120568668631743590605312332415438528551659585519712) (231317547459976937582460121096857715552491255648659755538805658635255631441185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231317547459976937582460121096857715552491255648659755538805658635255631441185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231317547459976937582460121096857715552491255648659755538805658635255631441185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46543867376304247994075116120568668631743590605312332415438528551659585519712 : Int) * 231317547459976937582460121096857715552491255648659755538805658635255631441185 = (46543867376304247994075116120568668631743590605312332415438528551659585519712 : Int) * 231317547459976937582460121096857715552491255648659755538805658635255631441185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH3)) = q11EdgeS004G003082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 2 3 q11EdgeS004G003082P02LogH3 q11EdgeS004G003082P02LogH2 q11EdgeS004G003082P02LogH3_exact hBridge32
theorem q11EdgeS004G003082P02LogH1_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 1 5 = q11EdgeS004G003082P02LogH1 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH1 = N3.frac (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307) (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P02LogH2 = N3.frac (46543867376304247994075116120568668631743590605312332415438528551659585519712) (231317547459976937582460121096857715552491255648659755538805658635255631441185) := rfl
  have hInt19 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (231317547459976937582460121096857715552491255648659755538805658635255631441185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34191132436543017805321 : Int) * (46543867376304247994075116120568668631743590605312332415438528551659585519712 : Int) * (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) = (1591387533572112540108642061796153878987153446047283663284419517398727192685248665479638521423987552 : Int) * 4056658476574396772738569 * 231317547459976937582460121096857715552491255648659755538805658635255631441185 := rfl
  have hBridge23 : ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH2) = N3.frac (1591387533572112540108642061796153878987153446047283663284419517398727192685248665479638521423987552) (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 + (1591387533572112540108642061796153878987153446047283663284419517398727192685248665479638521423987552 : Int) * 3) * (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) = (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307 : Int) * 3 * 938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH2)) = N3.frac (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307) (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307 : Int) * 938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 = (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307 : Int) * 938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH2)) = q11EdgeS004G003082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 1 4 q11EdgeS004G003082P02LogH2 q11EdgeS004G003082P02LogH1 q11EdgeS004G003082P02LogH2_exact hBridge32
theorem q11EdgeS004G003082P02LogH0_exact : hsum (q11EdgeS004G003082P02LogY ^ 2) 0 6 = q11EdgeS004G003082P02LogH0 := by
  have hBridge1 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt2 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge6 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge8 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P02LogH0 = N3.frac (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332) (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P02LogH1 = N3.frac (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307) (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265) := rfl
  have hInt19 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34191132436543017805321 : Int) * (314383484094877368322515749072240338196358765272063535419047341490880869778211962772573134625658842307 : Int) * (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) = (10749127340549767519056656955909838203863798206718595454790601742344548742322692920478578050529869178889467507295224764515547 : Int) * 4056658476574396772738569 * 938376289683915767347221321031332552952114835478048755267288765920446427756580142321280488312704564265 := rfl
  have hBridge23 : ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH1) = N3.frac (10749127340549767519056656955909838203863798206718595454790601742344548742322692920478578050529869178889467507295224764515547) (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 + (10749127340549767519056656955909838203863798206718595454790601742344548742322692920478578050529869178889467507295224764515547 : Int) * 1) * (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) = (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332 : Int) * 1 * 3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH1)) = N3.frac (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332) (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332 : Int) * 3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 = (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332 : Int) * 3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P02LogY ^ 2) * q11EdgeS004G003082P02LogH1)) = q11EdgeS004G003082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 0 5 q11EdgeS004G003082P02LogH1 q11EdgeS004G003082P02LogH0 q11EdgeS004G003082P02LogH1_exact hBridge32
theorem q11EdgeS004G003082P02LogP0_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P02LogP0 := by
  have hBridge1 : q11EdgeS004G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P02LogP1_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P02LogP1 := by
  have hBridge1 : q11EdgeS004G003082P02LogP1 = N3.frac (34191132436543017805321) (4056658476574396772738569) := rfl
  have hBridge2 : q11EdgeS004G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt4 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge8 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge10 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34191132436543017805321 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 1 * 4056658476574396772738569 := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogP0 * (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34191132436543017805321 : Int) * 4056658476574396772738569 = (34191132436543017805321 : Int) * 4056658476574396772738569 := rfl
  have hBridge19 : (q11EdgeS004G003082P02LogP0 * (q11EdgeS004G003082P02LogY ^ 2)) = q11EdgeS004G003082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 0 q11EdgeS004G003082P02LogP0 q11EdgeS004G003082P02LogP1 q11EdgeS004G003082P02LogP0_exact hBridge19
theorem q11EdgeS004G003082P02LogP2_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P02LogP2 := by
  have hBridge1 : q11EdgeS004G003082P02LogP2 = N3.frac (1169033537293224081489967621320807635455913041) (16456477995562905649763854984454171283544020167761) := rfl
  have hBridge2 : q11EdgeS004G003082P02LogP1 = N3.frac (34191132436543017805321) (4056658476574396772738569) := rfl
  have hBridge3 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt4 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge8 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge10 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge9.trans hBridge8
  have hInt11 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16456477995562905649763854984454171283544020167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34191132436543017805321 : Int) * (34191132436543017805321 : Int) * (16456477995562905649763854984454171283544020167761 : Int) = (1169033537293224081489967621320807635455913041 : Int) * 4056658476574396772738569 * 4056658476574396772738569 := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogP1 * (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (1169033537293224081489967621320807635455913041) (16456477995562905649763854984454171283544020167761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16456477995562905649763854984454171283544020167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16456477995562905649763854984454171283544020167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1169033537293224081489967621320807635455913041 : Int) * 16456477995562905649763854984454171283544020167761 = (1169033537293224081489967621320807635455913041 : Int) * 16456477995562905649763854984454171283544020167761 := rfl
  have hBridge19 : (q11EdgeS004G003082P02LogP1 * (q11EdgeS004G003082P02LogY ^ 2)) = q11EdgeS004G003082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 1 q11EdgeS004G003082P02LogP1 q11EdgeS004G003082P02LogP2 q11EdgeS004G003082P02LogP1_exact hBridge19
theorem q11EdgeS004G003082P02LogP3_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P02LogP3 := by
  have hBridge1 : q11EdgeS004G003082P02LogP3 = N3.frac (39970580496352975561415551093506579383762107793606987200776043091161) (66758310955260299446597437545990682699131675511878717327216640298775074009) := rfl
  have hBridge2 : q11EdgeS004G003082P02LogP2 = N3.frac (1169033537293224081489967621320807635455913041) (16456477995562905649763854984454171283544020167761) := rfl
  have hBridge3 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt4 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge8 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge10 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge9.trans hBridge8
  have hInt11 : (16456477995562905649763854984454171283544020167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66758310955260299446597437545990682699131675511878717327216640298775074009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1169033537293224081489967621320807635455913041 : Int) * (34191132436543017805321 : Int) * (66758310955260299446597437545990682699131675511878717327216640298775074009 : Int) = (39970580496352975561415551093506579383762107793606987200776043091161 : Int) * 16456477995562905649763854984454171283544020167761 * 4056658476574396772738569 := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogP2 * (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (39970580496352975561415551093506579383762107793606987200776043091161) (66758310955260299446597437545990682699131675511878717327216640298775074009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66758310955260299446597437545990682699131675511878717327216640298775074009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66758310955260299446597437545990682699131675511878717327216640298775074009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39970580496352975561415551093506579383762107793606987200776043091161 : Int) * 66758310955260299446597437545990682699131675511878717327216640298775074009 = (39970580496352975561415551093506579383762107793606987200776043091161 : Int) * 66758310955260299446597437545990682699131675511878717327216640298775074009 := rfl
  have hBridge19 : (q11EdgeS004G003082P02LogP2 * (q11EdgeS004G003082P02LogY ^ 2)) = q11EdgeS004G003082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 2 q11EdgeS004G003082P02LogP2 q11EdgeS004G003082P02LogP3 q11EdgeS004G003082P02LogP2_exact hBridge19
theorem q11EdgeS004G003082P02LogP4_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P02LogP4 := by
  have hBridge1 : q11EdgeS004G003082P02LogP4 = N3.frac (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681) (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121) := rfl
  have hBridge2 : q11EdgeS004G003082P02LogP3 = N3.frac (39970580496352975561415551093506579383762107793606987200776043091161) (66758310955260299446597437545990682699131675511878717327216640298775074009) := rfl
  have hBridge3 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt4 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge8 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge10 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge9.trans hBridge8
  have hInt11 : (66758310955260299446597437545990682699131675511878717327216640298775074009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39970580496352975561415551093506579383762107793606987200776043091161 : Int) * (34191132436543017805321 : Int) * (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 : Int) = (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681 : Int) * 66758310955260299446597437545990682699131675511878717327216640298775074009 * 4056658476574396772738569 := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogP3 * (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681) (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681 : Int) * 270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 = (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681 : Int) * 270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 := rfl
  have hBridge19 : (q11EdgeS004G003082P02LogP3 * (q11EdgeS004G003082P02LogY ^ 2)) = q11EdgeS004G003082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 3 q11EdgeS004G003082P02LogP3 q11EdgeS004G003082P02LogP4 q11EdgeS004G003082P02LogP3_exact hBridge19
theorem q11EdgeS004G003082P02LogP5_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P02LogP5 := by
  have hBridge1 : q11EdgeS004G003082P02LogP5 = N3.frac (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601) (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849) := rfl
  have hBridge2 : q11EdgeS004G003082P02LogP4 = N3.frac (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681) (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121) := rfl
  have hBridge3 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt4 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge8 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge10 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge9.trans hBridge8
  have hInt11 : (270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1366639411316307939321566518701915895750433179880768617915136107130104916105592770953867681 : Int) * (34191132436543017805321 : Int) * (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 : Int) = (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601 : Int) * 270815668018446108902516975766618341400321741840706711476851014695655534706083735157656706583753121 * 4056658476574396772738569 := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogP4 * (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601) (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601 : Int) * 1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 = (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601 : Int) * 1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 := rfl
  have hBridge19 : (q11EdgeS004G003082P02LogP4 * (q11EdgeS004G003082P02LogY ^ 2)) = q11EdgeS004G003082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 4 q11EdgeS004G003082P02LogP4 q11EdgeS004G003082P02LogP5 q11EdgeS004G003082P02LogP4_exact hBridge19
theorem q11EdgeS004G003082P02LogP6_exact : (q11EdgeS004G003082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P02LogP6 := by
  have hBridge1 : q11EdgeS004G003082P02LogP6 = N3.frac (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921) (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081) := rfl
  have hBridge2 : q11EdgeS004G003082P02LogP5 = N3.frac (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601) (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849) := rfl
  have hBridge3 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hInt4 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge8 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge10 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge9.trans hBridge8
  have hInt11 : (1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46726949105315071373700097780867682287205859129180294560283015035205788680661784903320035740268333179873251730601 : Int) * (34191132436543017805321 : Int) * (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 : Int) = (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921 : Int) * 1098606675256187177745449685999820830260247764096501033007067648374919075996602231624911353909825583733617892472181370823849 * 4056658476574396772738569 := rfl
  have hBridge15 : (q11EdgeS004G003082P02LogP5 * (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921) (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921 : Int) * 4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 = (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921 : Int) * 4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 := rfl
  have hBridge19 : (q11EdgeS004G003082P02LogP5 * (q11EdgeS004G003082P02LogY ^ 2)) = q11EdgeS004G003082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02LogY ^ 2) 5 q11EdgeS004G003082P02LogP5 q11EdgeS004G003082P02LogP6 q11EdgeS004G003082P02LogP5_exact hBridge19
def q11EdgeS004G003082P02LogPositive : QI := ⟨((330448123081 : Rat) / 274877906944), ((1321792492327 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P02LogPositive_exact : logPos q11EdgeS004G003082P02LogArgument q11EdgeS004G003082P02LogK = q11EdgeS004G003082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P02LogArgument q11EdgeS004G003082P02LogK q11EdgeS004G003082P02LogDown q11EdgeS004G003082P02LogUp q11EdgeS004G003082P02LogY q11EdgeS004G003082P02LogH0 q11EdgeS004G003082P02LogP6 q11EdgeS004G003082P02LogPositive
    q11EdgeS004G003082P02LogDown_exact q11EdgeS004G003082P02LogUp_exact q11EdgeS004G003082P02LogY_exact q11EdgeS004G003082P02LogH0_exact q11EdgeS004G003082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P02LogDown = N3.frac (914603184387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P02LogUp = N3.frac (228650796097) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G003082P02LogY = N3.frac (-184908443389) (2014114812163) := rfl
  have hBridge7 : q11EdgeS004G003082P02LogH0 = N3.frac (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332) (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785) := rfl
  have hBridge8 : q11EdgeS004G003082P02LogP6 = N3.frac (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921) (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (914603184387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 914603184386 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2014114812163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014114812162 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-184908443389 : Int) * 1 < (0 : Int) * 2014114812163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184908443388 rfl
  have hBridge16 : q11EdgeS004G003082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082P02LogY) = N3.frac (184908443389) (2014114812163) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-184908443389) (2014114812163))
  have hInt18 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-184908443389 : Int) * (3817421257103238338407039818945289015055622300801094674824280003361439147070549425500796419348075516815875464923403674669152332 : Int) * (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) = (-705873422411039360425912546800513783528656104893845144028974742524243400231663133634340487681437525987245225942263243598755527286239333148 : Int) * 2014114812163 * 3806672129762688570887983161989379176851758502594376079369489401619094598328226732580317841297545647636985997416108449904636785 := rfl
  have hBridge22 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0) = N3.frac (-705873422411039360425912546800513783528656104893845144028974742524243400231663133634340487681437525987245225942263243598755527286239333148) (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-705873422411039360425912546800513783528656104893845144028974742524243400231663133634340487681437525987245225942263243598755527286239333148 : Int) * (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) = (-1411746844822078720851825093601027567057312209787690288057949485048486800463326267268680975362875051974490451884526487197511054572478666296 : Int) * 1 * 7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) = N3.frac (-1411746844822078720851825093601027567057312209787690288057949485048486800463326267268680975362875051974490451884526487197511054572478666296) (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8976249252502313931834220465258202718558217160001511377266491992284314102215226831348928513920794113745718253782933206248497917129318133812289645430583538901203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184908443389 : Int) * (1597647305215432882197486745125367731810436789099657514653786728491945520851387092672528664639843293904187151481914563157738720156327921 : Int) * (8976249252502313931834220465258202718558217160001511377266491992284314102215226831348928513920794113745718253782933206248497917129318133812289645430583538901203 : Int) = (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * 2014114812163 * 4456672081599227314819800060604775150563581084701167303892605364420416877314886099127998508440009604015561297767962949031884661219164369083427332081 := rfl
  have hBridge32 : ((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) = N3.frac (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269) (8976249252502313931834220465258202718558217160001511377266491992284314102215226831348928513920794113745718253782933206248497917129318133812289645430583538901203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2014114812163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-184908443389 : Int) * (-184908443389 : Int) * (4056658476574396772738569 : Int) = (34191132436543017805321 : Int) * 2014114812163 * 2014114812163 := rfl
  have hBridge37 : (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) = N3.frac (34191132436543017805321) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082P02LogY ^ 2) = (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogY) := pow_two q11EdgeS004G003082P02LogY
  have hBridge39 : (q11EdgeS004G003082P02LogY ^ 2) = N3.frac (34191132436543017805321) (4056658476574396772738569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4056658476574396772738569 - (34191132436543017805321 : Int) * 1) * (4056658476574396772738569 : Int) = (4022467344137853754933248 : Int) * 1 * 4056658476574396772738569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2)) = N3.frac (4022467344137853754933248) (4056658476574396772738569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8976249252502313931834220465258202718558217160001511377266491992284314102215226831348928513920794113745718253782933206248497917129318133812289645430583538901203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4056658476574396772738569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8900593850710913372094401848029359707305825130094959080369277197152653499813872522312645280278718975851212673943814911119669923509999764887538106517262461566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4022467344137853754933248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * 4056658476574396772738569 * (8900593850710913372094401848029359707305825130094959080369277197152653499813872522312645280278718975851212673943814911119669923509999764887538106517262461566976 : Int) = (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * 8976249252502313931834220465258202718558217160001511377266491992284314102215226831348928513920794113745718253782933206248497917129318133812289645430583538901203 * (4022467344137853754933248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))) = N3.frac (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269) (8900593850710913372094401848029359707305825130094959080369277197152653499813872522312645280278718975851212673943814911119669923509999764887538106517262461566976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8900593850710913372094401848029359707305825130094959080369277197152653499813872522312645280278718975851212673943814911119669923509999764887538106517262461566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * (4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 : Int) = (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * 1 * 8900593850710913372094401848029359707305825130094959080369277197152653499813872522312645280278718975851212673943814911119669923509999764887538106517262461566976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2)))) = N3.frac (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269) (4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G003082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((228650796097 : Int) * 1099511627776 - (914603184387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G003082P02LogUp - q11EdgeS004G003082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (914603184387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (914603184387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (914603184387 : Int) = (1 : Int) * 1099511627776 * (914603184387 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082P02LogUp - q11EdgeS004G003082P02LogDown) / q11EdgeS004G003082P02LogDown) = N3.frac (1) (914603184387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1411746844822078720851825093601027567057312209787690288057949485048486800463326267268680975362875051974490451884526487197511054572478666296 : Int) * 4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 - (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * 7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955) * (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 : Int) = (-315483643416028277691019494877159697660215457816345618113550975247625116957879635381878321140384898520637920325600008721270589146738806245254406214473508949877421 : Int) * 7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 * 4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) = N3.frac (-315483643416028277691019494877159697660215457816345618113550975247625116957879635381878321140384898520637920325600008721270589146738806245254406214473508949877421) (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-315483643416028277691019494877159697660215457816345618113550975247625116957879635381878321140384898520637920325600008721270589146738806245254406214473508949877421 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880) * (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 : Int) = (196432461429768793810443417360309862814348929614405060783618498840290333091171253219110660728000941126806213113370646127962640011663624902783222057548569914756537541991785725667 : Int) * 1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogK : Rat) * L2.lo)) = N3.frac (196432461429768793810443417360309862814348929614405060783618498840290333091171253219110660728000941126806213113370646127962640011663624902783222057548569914756537541991785725667) (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (190373812917983424903130261749516860406263481949253291441231762272431755412685606727242690717072600316817604414909374487837384475074994971205676167174780427960320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1411746844822078720851825093601027567057312209787690288057949485048486800463326267268680975362875051974490451884526487197511054572478666296 : Int) * 4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 + (295418476292016275546943083729091930945277485496596953827648161219832421684820829307563563301036229784713678689854766458987395213279674610348564269 : Int) * 7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955) * (190373812917983424903130261749516860406263481949253291441231762272431755412685606727242690717072600316817604414909374487837384475074994971205676167174780427960320 : Int) = (-35053738157311200607141626927220950165082673003279750494413177288130869763748929379686778789090897175210680269851753243186600108507265105660020096113726728376699 : Int) * 7667074721603104652719917116424145242185763134149109925279459525615261984985984319311882101235843796283286236997206473930114613483015215955 * 4450296925355456686047200924014679853652912565047479540184638598576326749906936261156322640139359487925606336971907455559834961754999882443769053258631230783488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) = N3.frac (-35053738157311200607141626927220950165082673003279750494413177288130869763748929379686778789090897175210680269851753243186600108507265105660020096113726728376699) (190373812917983424903130261749516860406263481949253291441231762272431755412685606727242690717072600316817604414909374487837384475074994971205676167174780427960320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (190373812917983424903130261749516860406263481949253291441231762272431755412685606727242690717072600316817604414909374487837384475074994971205676167174780427960320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (914603184387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35053738157311200607141626927220950165082673003279750494413177288130869763748929379686778789090897175210680269851753243186600108507265105660020096113726728376699 : Int) * 914603184387 + (1 : Int) * 190373812917983424903130261749516860406263481949253291441231762272431755412685606727242690717072600316817604414909374487837384475074994971205676167174780427960320) * (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 : Int) = (-315483643413927463729290186427449139206967320131814395745762804636145477590472198756509757437046470389929895354503933102176437375561904700554190834573927618420051 : Int) * 190373812917983424903130261749516860406263481949253291441231762272431755412685606727242690717072600316817604414909374487837384475074994971205676167174780427960320 * 914603184387 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogUp - q11EdgeS004G003082P02LogDown) / q11EdgeS004G003082P02LogDown)) = N3.frac (-315483643413927463729290186427449139206967320131814395745762804636145477590472198756509757437046470389929895354503933102176437375561904700554190834573927618420051) (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-315483643413927463729290186427449139206967320131814395745762804636145477590472198756509757437046470389929895354503933102176437375561904700554190834573927618420051 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880) * (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 : Int) = (196432461429969143042655106077411366196221534213024762727502481812107940838568638658627904618836395023500243246046139599565734937605594801529835397969381686238916708691113771293 : Int) * 1713364316261850824128172355745651743656371337543279622971085860451885798714170460545184216453653402851358439734184370390536460275674954740851085504573023851642880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogUp - q11EdgeS004G003082P02LogDown) / q11EdgeS004G003082P02LogDown)) + ((q11EdgeS004G003082P02LogK : Rat) * L2.hi)) = N3.frac (196432461429969143042655106077411366196221534213024762727502481812107940838568638658627904618836395023500243246046139599565734937605594801529835397969381686238916708691113771293) (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1321792492324 : Int) * 163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 ≤ (196432461429768793810443417360309862814348929614405060783618498840290333091171253219110660728000941126806213113370646127962640011663624902783222057548569914756537541991785725667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152279812380896854948925036271706291537872011966660779262012010766362407047382826719272451845298357616653165034858172283477061502281262783168257425396580621042276449124553326592 rfl
  have hInt115 : (196432461429768793810443417360309862814348929614405060783618498840290333091171253219110660728000941126806213113370646127962640011663624902783222057548569914756537541991785725667 : Int) * 1099511627776 < ((1321792492324 : Int)+1) * 163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11119341925691396558659760228085020074864817556738537809052543491210320033360053200274077586393136643310675424410814455732729707480829305612249233593614066957723550875446673407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogK : Rat) * L2.lo))) = N3.frac (1321792492324) 1099511627776 := root129_rdn_cert (1321792492324 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1321792492327 : Int)-1) * 163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 < (196432461429969143042655106077411366196221534213024762727502481812107940838568638658627904618836395023500243246046139599565734937605594801529835397969381686238916708691113771293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45767814200466025887842595291640081601569960023691670157326729970384845015983092913860955507770585296350557062700333026958972569639814698970811797309045323850909060776610234367 rfl
  have hInt119 : (196432461429969143042655106077411366196221534213024762727502481812107940838568638658627904618836395023500243246046139599565734937605594801529835397969381686238916708691113771293 : Int) * 1099511627776 ≤ (1321792492327 : Int) * 163399154306588251507584796499791311612736829523399317071064554257572727080742879919546529431691494259963840459268986739209791209762092088780506658990194688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117631340106122225619742201208151230011166869499707646913737824287187882064759787005685573923920908963613283396568653712250818640122277389809694861681149364149090939223389765632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogUp - q11EdgeS004G003082P02LogDown) / q11EdgeS004G003082P02LogDown)) + ((q11EdgeS004G003082P02LogK : Rat) * L2.hi))) = N3.frac (1321792492327) 1099511627776 := root129_rup_cert (1321792492327 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082P02LogPositive.lo = N3.frac (330448123081) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G003082P02LogPositive.hi = N3.frac (1321792492327) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1321792492324 : Int) * 274877906944 = (330448123081 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogK : Rat) * L2.lo))) = q11EdgeS004G003082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1321792492327 : Int) * 1099511627776 = (1321792492327 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082P02LogY * q11EdgeS004G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P02LogY) * q11EdgeS004G003082P02LogP6) / ((1 : Rat) - (q11EdgeS004G003082P02LogY ^ 2))))) + ((q11EdgeS004G003082P02LogUp - q11EdgeS004G003082P02LogDown) / q11EdgeS004G003082P02LogDown)) + ((q11EdgeS004G003082P02LogK : Rat) * L2.hi))) = q11EdgeS004G003082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082P02LogValue : QI := ⟨((330448123081 : Rat) / 274877906944), ((1321792492327 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P02LogValue_exact : logI q11EdgeS004G003082P02LogArgument = q11EdgeS004G003082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P02LogArgument q11EdgeS004G003082P02LogK q11EdgeS004G003082P02LogPositive q11EdgeS004G003082P02LogValue q11EdgeS004G003082P02LogK_exact q11EdgeS004G003082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P02LogArgument = N3.frac (153738350344866447721814615220150238150681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (153738350344866447721814615220150238150681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153738350344866447721814615220150238150680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P02LogPositive.lo = N3.frac (330448123081) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G003082P02LogPositive.hi = N3.frac (1321792492327) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082P02LogValue.lo = N3.frac (330448123081) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G003082P02LogValue.hi = N3.frac (1321792492327) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330448123081 : Int) * 274877906944 = (330448123081 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G003082P02LogPositive.lo = q11EdgeS004G003082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1321792492327 : Int) * 1099511627776 = (1321792492327 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082P02LogPositive.hi = q11EdgeS004G003082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P02AtanMagnitude : Rat := ((371557185890561736709 : Rat) / 125234212410000000000)
def q11EdgeS004G003082P02AtanReduced : Rat := ((125234212410000000000 : Rat) / 371557185890561736709)
def q11EdgeS004G003082P02AtanRatio : Rat := ((129379663749438263291 : Rat) / 1611462955972246946836)
def q11EdgeS004G003082P02AtanDown : Rat := ((44138291905 : Rat) / 549755813888)
def q11EdgeS004G003082P02AtanUp : Rat := ((88276583811 : Rat) / 1099511627776)
def q11EdgeS004G003082P02AtanIndex : Nat := 1
theorem q11EdgeS004G003082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P02AtanArgument = q11EdgeS004G003082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P02AtanArgument = N3.frac (371557185890561736709) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (371557185890561736709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371557185890561736709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P02AtanMagnitude = N3.frac (371557185890561736709) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (371557185890561736709 : Int) * 125234212410000000000 = (371557185890561736709 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P02AtanArgument = q11EdgeS004G003082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P02AtanMagnitude = q11EdgeS004G003082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P02AtanMagnitude = N3.frac (371557185890561736709) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (371557185890561736709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246322973480561736708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (371557185890561736709 : Int) = (125234212410000000000 : Int) * 1 * (371557185890561736709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P02AtanMagnitude) = N3.frac (125234212410000000000) (371557185890561736709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P02AtanReduced = N3.frac (125234212410000000000) (371557185890561736709) := rfl
  have hInt14 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 371557185890561736709 = (125234212410000000000 : Int) * 371557185890561736709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P02AtanMagnitude) = q11EdgeS004G003082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P02AtanIndex_exact : atIdx q11EdgeS004G003082P02AtanReduced = q11EdgeS004G003082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P02AtanReduced = N3.frac (125234212410000000000) (371557185890561736709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (371557185890561736709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371557185890561736708 rfl
  have hInt12 : (1 : Int) * 371557185890561736709 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630316513389438263291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (371557185890561736709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371557185890561736708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (125234212410000000000 : Int) * 8 < (3 : Int) * 371557185890561736709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112797858391685210126 rfl
  have hBridge25 : q11EdgeS004G003082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082P02AtanIndex]
theorem q11EdgeS004G003082P02AtanRatio_exact : (q11EdgeS004G003082P02AtanReduced - (q11EdgeS004G003082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P02AtanReduced * ((q11EdgeS004G003082P02AtanIndex : Rat) / 4)) = q11EdgeS004G003082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P02AtanReduced = N3.frac (125234212410000000000) (371557185890561736709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1486228743562246946836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 4 - (1 : Int) * 371557185890561736709) * (1486228743562246946836 : Int) = (129379663749438263291 : Int) * 371557185890561736709 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082P02AtanReduced - ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (129379663749438263291) (1486228743562246946836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (1 : Int) * (371557185890561736709 : Int) = (31308553102500000000 : Int) * 371557185890561736709 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082P02AtanReduced * ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (31308553102500000000) (371557185890561736709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 371557185890561736709 + (31308553102500000000 : Int) * 1) * (371557185890561736709 : Int) = (402865738993061736709 : Int) * 1 * 371557185890561736709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P02AtanReduced * ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (402865738993061736709) (371557185890561736709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1486228743562246946836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (371557185890561736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1611462955972246946836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402865738993061736709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129379663749438263291 : Int) * 371557185890561736709 * (1611462955972246946836 : Int) = (129379663749438263291 : Int) * 1486228743562246946836 * (402865738993061736709 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P02AtanReduced - ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P02AtanReduced * ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129379663749438263291) (1611462955972246946836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P02AtanRatio = N3.frac (129379663749438263291) (1611462955972246946836) := rfl
  have hInt35 : (1611462955972246946836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1611462955972246946836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129379663749438263291 : Int) * 1611462955972246946836 = (129379663749438263291 : Int) * 1611462955972246946836 := rfl
  have hBridge38 : ((q11EdgeS004G003082P02AtanReduced - ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P02AtanReduced * ((q11EdgeS004G003082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P02AtanDown_exact : rdn q11EdgeS004G003082P02AtanRatio = q11EdgeS004G003082P02AtanDown := by
  have hBridge1 : q11EdgeS004G003082P02AtanRatio = N3.frac (129379663749438263291) (1611462955972246946836) := rfl
  have hInt2 : 0 < (1611462955972246946836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88276583810 : Int) * 1611462955972246946836 ≤ (129379663749438263291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662006640321108445656 rfl
  have hInt4 : (129379663749438263291 : Int) * 1099511627776 < ((88276583810 : Int)+1) * 1611462955972246946836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949456315651138501179 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P02AtanRatio) = N3.frac (88276583810) 1099511627776 := root129_rdn_cert (88276583810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88276583810 : Int) * 549755813888 = (44138291905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P02AtanRatio) = q11EdgeS004G003082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P02AtanUp_exact : rup q11EdgeS004G003082P02AtanRatio = q11EdgeS004G003082P02AtanUp := by
  have hBridge1 : q11EdgeS004G003082P02AtanRatio = N3.frac (129379663749438263291) (1611462955972246946836) := rfl
  have hInt2 : 0 < (1611462955972246946836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88276583811 : Int)-1) * 1611462955972246946836 < (129379663749438263291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662006640321108445655 rfl
  have hInt4 : (129379663749438263291 : Int) * 1099511627776 ≤ (88276583811 : Int) * 1611462955972246946836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 949456315651138501180 rfl
  have hBridge5 : (rup q11EdgeS004G003082P02AtanRatio) = N3.frac (88276583811) 1099511627776 := root129_rup_cert (88276583811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P02AtanUp = N3.frac (88276583811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88276583811 : Int) * 1099511627776 = (88276583811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P02AtanRatio) = q11EdgeS004G003082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P02AtanH0 : Rat := ((1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G003082P02AtanH1 : Rat := ((1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G003082P02AtanH2 : Rat := ((19043992417862494443530404246411481702607073708272358691459287204400013637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G003082P02AtanH3 : Rat := ((8997942590367045475634060907591606400618593899839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G003082P02AtanH4 : Rat := ((3307012304629611333680759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G003082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P02AtanP1 : Rat := ((1948188812290988529025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G003082P02AtanP2 : Rat := ((3795439648335772537418358860624133267450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G003082P02AtanP3 : Rat := ((7394233060613395877047687835619363784726902920318524280566890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G003082P02AtanP4 : Rat := ((14405362124159172706567148762294246059027193412298714721878229498113593396086812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G003082P02AtanP5 : Rat := ((28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G003082P02AtanP6 : Rat := ((54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G003082P02AtanH6_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 6 0 = q11EdgeS004G003082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P02AtanH5_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 5 1 = q11EdgeS004G003082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1948188812290988529025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH6)) = q11EdgeS004G003082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P02AtanDown ^ 2) 5 0 q11EdgeS004G003082P02AtanH6 q11EdgeS004G003082P02AtanH5 q11EdgeS004G003082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_65e2904e5d0bb982 : q11EdgeS004G003082P02AtanH4 = N3.frac (3307012304629611333680759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanH4_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 4 2 = q11EdgeS004G003082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH4 = N3.frac (3307012304629611333680759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65e2904e5d0bb982
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1948188812290988529025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1948188812290988529025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH5) = N3.frac (-1948188812290988529025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1948188812290988529025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307012304629611333680759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH5)) = N3.frac (3307012304629611333680759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307012304629611333680759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307012304629611333680759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH5)) = q11EdgeS004G003082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P02AtanDown ^ 2) 4 1 q11EdgeS004G003082P02AtanH5 q11EdgeS004G003082P02AtanH4 q11EdgeS004G003082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_41a0ae466731e8c4 : q11EdgeS004G003082P02AtanH3 = N3.frac (8997942590367045475634060907591606400618593899839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanH3_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 3 3 = q11EdgeS004G003082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH3 = N3.frac (8997942590367045475634060907591606400618593899839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_41a0ae466731e8c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P02AtanH4 = N3.frac (3307012304629611333680759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65e2904e5d0bb982
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1948188812290988529025 : Int) * (3307012304629611333680759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6442684373988047250176999262913540500355529975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH4) = N3.frac (-6442684373988047250176999262913540500355529975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6442684373988047250176999262913540500355529975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997942590367045475634060907591606400618593899839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH4)) = N3.frac (8997942590367045475634060907591606400618593899839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997942590367045475634060907591606400618593899839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997942590367045475634060907591606400618593899839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH4)) = q11EdgeS004G003082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P02AtanDown ^ 2) 3 2 q11EdgeS004G003082P02AtanH4 q11EdgeS004G003082P02AtanH3 q11EdgeS004G003082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_673bf7bbe83d940a : q11EdgeS004G003082P02AtanH2 = N3.frac (19043992417862494443530404246411481702607073708272358691459287204400013637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanH2_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 2 4 = q11EdgeS004G003082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH2 = N3.frac (19043992417862494443530404246411481702607073708272358691459287204400013637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_673bf7bbe83d940a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P02AtanH3 = N3.frac (8997942590367045475634060907591606400618593899839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_41a0ae466731e8c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1948188812290988529025 : Int) * (8997942590367045475634060907591606400618593899839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17529691088189675047747800764086570317480072516790567890245988794326975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH3) = N3.frac (-17529691088189675047747800764086570317480072516790567890245988794326975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17529691088189675047747800764086570317480072516790567890245988794326975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19043992417862494443530404246411481702607073708272358691459287204400013637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH3)) = N3.frac (19043992417862494443530404246411481702607073708272358691459287204400013637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19043992417862494443530404246411481702607073708272358691459287204400013637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19043992417862494443530404246411481702607073708272358691459287204400013637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH3)) = q11EdgeS004G003082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P02AtanDown ^ 2) 2 3 q11EdgeS004G003082P02AtanH3 q11EdgeS004G003082P02AtanH2 q11EdgeS004G003082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9bdb8e7de0304c30 : q11EdgeS004G003082P02AtanH1 = N3.frac (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanH1_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 1 5 = q11EdgeS004G003082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH1 = N3.frac (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bdb8e7de0304c30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P02AtanH2 = N3.frac (19043992417862494443530404246411481702607073708272358691459287204400013637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_673bf7bbe83d940a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1948188812290988529025 : Int) * (19043992417862494443530404246411481702607073708272358691459287204400013637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7420258593966824793947031945507257612177740585205579187496373782960355110906838743984114062785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH2) = N3.frac (-7420258593966824793947031945507257612177740585205579187496373782960355110906838743984114062785) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7420258593966824793947031945507257612177740585205579187496373782960355110906838743984114062785 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH2)) = N3.frac (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH2)) = q11EdgeS004G003082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P02AtanDown ^ 2) 1 4 q11EdgeS004G003082P02AtanH2 q11EdgeS004G003082P02AtanH1 q11EdgeS004G003082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf942ed1cc6f0385 : q11EdgeS004G003082P02AtanH0 = N3.frac (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanH0_exact : hsum (-q11EdgeS004G003082P02AtanDown ^ 2) 0 6 = q11EdgeS004G003082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge8 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (-1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P02AtanH0 = N3.frac (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf942ed1cc6f0385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P02AtanH1 = N3.frac (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bdb8e7de0304c30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1948188812290988529025 : Int) * (1919974293350291882367185835730924533298856418260055318694404452025370725573968032565798081571391 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3740472438191335137549986795000282759457310542096551138245706847540830322708800608905405382997142205759118027613123775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH1) = N3.frac (-3740472438191335137549986795000282759457310542096551138245706847540830322708800608905405382997142205759118027613123775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3740472438191335137549986795000282759457310542096551138245706847540830322708800608905405382997142205759118027613123775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH1)) = N3.frac (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P02AtanDown ^ 2)) * q11EdgeS004G003082P02AtanH1)) = q11EdgeS004G003082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P02AtanDown ^ 2) 0 5 q11EdgeS004G003082P02AtanH1 q11EdgeS004G003082P02AtanH0 q11EdgeS004G003082P02AtanH1_exact hBridge33
theorem q11EdgeS004G003082P02AtanP0_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb761682f849ff8a : q11EdgeS004G003082P02AtanP1 = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanP1_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP1 = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb761682f849ff8a
  have hBridge2 : q11EdgeS004G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge10 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1948188812290988529025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02AtanP0 * (q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1948188812290988529025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1948188812290988529025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P02AtanP0 * (q11EdgeS004G003082P02AtanDown ^ 2)) = q11EdgeS004G003082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02AtanDown ^ 2) 0 q11EdgeS004G003082P02AtanP0 q11EdgeS004G003082P02AtanP1 q11EdgeS004G003082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3543aea73607dec8 : q11EdgeS004G003082P02AtanP2 = N3.frac (3795439648335772537418358860624133267450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanP2_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP2 = N3.frac (3795439648335772537418358860624133267450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3543aea73607dec8
  have hBridge2 : q11EdgeS004G003082P02AtanP1 = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb761682f849ff8a
  have hBridge3 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge10 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1948188812290988529025 : Int) * (1948188812290988529025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3795439648335772537418358860624133267450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02AtanP1 * (q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (3795439648335772537418358860624133267450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3795439648335772537418358860624133267450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3795439648335772537418358860624133267450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P02AtanP1 * (q11EdgeS004G003082P02AtanDown ^ 2)) = q11EdgeS004G003082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02AtanDown ^ 2) 1 q11EdgeS004G003082P02AtanP1 q11EdgeS004G003082P02AtanP2 q11EdgeS004G003082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb52bbd717b201cc : q11EdgeS004G003082P02AtanP3 = N3.frac (7394233060613395877047687835619363784726902920318524280566890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanP3_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP3 = N3.frac (7394233060613395877047687835619363784726902920318524280566890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb52bbd717b201cc
  have hBridge2 : q11EdgeS004G003082P02AtanP2 = N3.frac (3795439648335772537418358860624133267450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3543aea73607dec8
  have hBridge3 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge10 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3795439648335772537418358860624133267450625 : Int) * (1948188812290988529025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7394233060613395877047687835619363784726902920318524280566890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02AtanP2 * (q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (7394233060613395877047687835619363784726902920318524280566890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7394233060613395877047687835619363784726902920318524280566890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7394233060613395877047687835619363784726902920318524280566890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P02AtanP2 * (q11EdgeS004G003082P02AtanDown ^ 2)) = q11EdgeS004G003082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02AtanDown ^ 2) 2 q11EdgeS004G003082P02AtanP2 q11EdgeS004G003082P02AtanP3 q11EdgeS004G003082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65f19633b8ec1689 : q11EdgeS004G003082P02AtanP4 = N3.frac (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanP4_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP4 = N3.frac (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_65f19633b8ec1689
  have hBridge2 : q11EdgeS004G003082P02AtanP3 = N3.frac (7394233060613395877047687835619363784726902920318524280566890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb52bbd717b201cc
  have hBridge3 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge10 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7394233060613395877047687835619363784726902920318524280566890625 : Int) * (1948188812290988529025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02AtanP3 * (q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P02AtanP3 * (q11EdgeS004G003082P02AtanDown ^ 2)) = q11EdgeS004G003082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02AtanDown ^ 2) 3 q11EdgeS004G003082P02AtanP3 q11EdgeS004G003082P02AtanP4 q11EdgeS004G003082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf7fa87d5a8b6805 : q11EdgeS004G003082P02AtanP5 = N3.frac (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanP5_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP5 = N3.frac (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf7fa87d5a8b6805
  have hBridge2 : q11EdgeS004G003082P02AtanP4 = N3.frac (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_65f19633b8ec1689
  have hBridge3 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge10 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14405362124159172706567148762294246059027193412298714721878229498113593396086812890625 : Int) * (1948188812290988529025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02AtanP4 * (q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P02AtanP4 * (q11EdgeS004G003082P02AtanDown ^ 2)) = q11EdgeS004G003082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02AtanDown ^ 2) 4 q11EdgeS004G003082P02AtanP4 q11EdgeS004G003082P02AtanP5 q11EdgeS004G003082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7146f40faf8c614d : q11EdgeS004G003082P02AtanP6 = N3.frac (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanP6_exact : (q11EdgeS004G003082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P02AtanP6 = N3.frac (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7146f40faf8c614d
  have hBridge2 : q11EdgeS004G003082P02AtanP5 = N3.frac (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf7fa87d5a8b6805
  have hBridge3 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44138291905 : Int) * (44138291905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948188812290988529025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P02AtanDown ^ 2) = (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanDown) := pow_two q11EdgeS004G003082P02AtanDown
  have hBridge10 : (q11EdgeS004G003082P02AtanDown ^ 2) = N3.frac (1948188812290988529025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28064365327287250308691405226286200199900221854538185556661831675410735746200852008937260561743376962890625 : Int) * (1948188812290988529025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P02AtanP5 * (q11EdgeS004G003082P02AtanDown ^ 2)) = N3.frac (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P02AtanP5 * (q11EdgeS004G003082P02AtanDown ^ 2)) = q11EdgeS004G003082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P02AtanDown ^ 2) 5 q11EdgeS004G003082P02AtanP5 q11EdgeS004G003082P02AtanP6 q11EdgeS004G003082P02AtanP5_exact hBridge19
def q11EdgeS004G003082P02AtanSeries : QI := ⟨((302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995 : Rat) / (9009 * 2 ^ 507)), ((302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G003082P02AtanShifted : QI := ⟨((585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G003082P02AtanPositive : QI := ⟨((2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G003082P02AtanValue : QI := ⟨((1369664300891 : Rat) / 1099511627776), ((1369664300893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_07cd7755254f8180 : q11EdgeS004G003082P02AtanSeries.lo = N3.frac (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e42d547be08e8ae4 : q11EdgeS004G003082P02AtanSeries.hi = N3.frac (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanSeries_exact : atser q11EdgeS004G003082P02AtanRatio = q11EdgeS004G003082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P02AtanRatio q11EdgeS004G003082P02AtanDown q11EdgeS004G003082P02AtanUp q11EdgeS004G003082P02AtanH0 q11EdgeS004G003082P02AtanP6 q11EdgeS004G003082P02AtanSeries
    q11EdgeS004G003082P02AtanDown_exact q11EdgeS004G003082P02AtanUp_exact q11EdgeS004G003082P02AtanH0_exact q11EdgeS004G003082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P02AtanDown = N3.frac (44138291905) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082P02AtanUp = N3.frac (88276583811) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P02AtanH0 = N3.frac (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf942ed1cc6f0385
  have hBridge7 : q11EdgeS004G003082P02AtanP6 = N3.frac (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7146f40faf8c614d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44138291905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44138291905 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (44138291905 : Int) * (1743817306384296606885449999726569276723439285581586939478597002217565421686735484428540131553658636295296446598474779457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (76969117298180903742811024985213484920223885142544742027841882983736834900843548278228486439522486059526022338472724143453563395585 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanH0) = N3.frac (76969117298180903742811024985213484920223885142544742027841882983736834900843548278228486439522486059526022338472724143453563395585) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44138291905 : Int) * (54674682554668147746243671683372192718894994393154811037491796673287938074026892646159266694599651818576905256655114980712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) = N3.frac (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) / (13 : Rat)) = N3.frac (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((76969117298180903742811024985213484920223885142544742027841882983736834900843548278228486439522486059526022338472724143453563395585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanH0) - ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) / (13 : Rat))) = N3.frac (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((76969117298180903742811024985213484920223885142544742027841882983736834900843548278228486439522486059526022338472724143453563395585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2413247098411153825629371048019664576986502871568405383427928820608490926826962486436275590486983919079711545909772408930044011402587890625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (302412347947834786638654943920984206852245105855763098275571322204304376380069721897673734397949044127067695382349811719191634917147059896339300982407760245 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanH0) + ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) / (13 : Rat))) = N3.frac (302412347947834786638654943920984206852245105855763098275571322204304376380069721897673734397949044127067695382349811719191634917147059896339300982407760245) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88276583811 : Int) * 549755813888 - (44138291905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G003082P02AtanUp - q11EdgeS004G003082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((302412347947834786638654943920984206852245105855763098275571322204304376380069721897673734397949044127067695382349811719191634917147059896339300982407760245 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanH0) + ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P02AtanUp - q11EdgeS004G003082P02AtanDown)) = N3.frac (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082P02AtanSeries.lo = N3.frac (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07cd7755254f8180
  have hBridge52 : q11EdgeS004G003082P02AtanSeries.hi = N3.frac (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e42d547be08e8ae4
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanH0) - ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) / (13 : Rat))) = q11EdgeS004G003082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanH0) + ((q11EdgeS004G003082P02AtanDown * q11EdgeS004G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P02AtanUp - q11EdgeS004G003082P02AtanDown)) = q11EdgeS004G003082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef2099c656c4b2af : q11EdgeS004G003082P02AtanShifted.lo = N3.frac (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12becd025488c940 : q11EdgeS004G003082P02AtanShifted.hi = N3.frac (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanShifted_exact : atanS q11EdgeS004G003082P02AtanReduced = q11EdgeS004G003082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P02AtanReduced q11EdgeS004G003082P02AtanRatio q11EdgeS004G003082P02AtanIndex q11EdgeS004G003082P02AtanSeries q11EdgeS004G003082P02AtanShifted
    q11EdgeS004G003082P02AtanIndex_exact q11EdgeS004G003082P02AtanRatio_exact q11EdgeS004G003082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P02AtanSeries.lo = N3.frac (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07cd7755254f8180
  have hBridge9 : q11EdgeS004G003082P02AtanSeries.hi = N3.frac (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e42d547be08e8ae4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (302412347947831441878176546061781884543972550600659394982591328394442945270724358529249152227942843449099280422637967238989003972588282855339496995591353995 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082P02AtanSeries.lo) = N3.frac (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (302412347951267871683796151686184012692480290822619680388275023998504833539403825168551086506306446187919623991746647757091140808951880552210237037378996597 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082P02AtanSeries.hi) = N3.frac (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P02AtanShifted.lo = N3.frac (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef2099c656c4b2af
  have hBridge21 : q11EdgeS004G003082P02AtanShifted.hi = N3.frac (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12becd025488c940
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082P02AtanSeries.lo) = q11EdgeS004G003082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082P02AtanSeries.hi) = q11EdgeS004G003082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_767f9a68db6ea33f : q11EdgeS004G003082P02AtanPositive.lo = N3.frac (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4047a7dc1e12c17f : q11EdgeS004G003082P02AtanPositive.hi = N3.frac (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P02AtanPositive_exact : atanP q11EdgeS004G003082P02AtanMagnitude = q11EdgeS004G003082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P02AtanMagnitude q11EdgeS004G003082P02AtanReduced q11EdgeS004G003082P02AtanShifted q11EdgeS004G003082P02AtanPositive
    q11EdgeS004G003082P02AtanReduced_exact q11EdgeS004G003082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P02AtanMagnitude = N3.frac (371557185890561736709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (371557185890561736709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246322973480561736708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P02AtanShifted.lo = N3.frac (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef2099c656c4b2af
  have hBridge24 : q11EdgeS004G003082P02AtanShifted.hi = N3.frac (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12becd025488c940
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (585144736401018078487798345095503509300451683646936581017437182119259374700626190681256201063217175547065873009662804304373786665543823444854290714673569010260248775693049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P02AtanShifted.hi) = N3.frac (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (585144736399379461061322324531922313598906616969598665291329801242041513160344923775134222285547798561780186079902690311989898707249085629531614133563356556637209627127047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P02AtanShifted.lo) = N3.frac (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P02AtanPositive.lo = N3.frac (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_767f9a68db6ea33f
  have hBridge46 : q11EdgeS004G003082P02AtanPositive.hi = N3.frac (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4047a7dc1e12c17f
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P02AtanShifted.hi) = q11EdgeS004G003082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P02AtanShifted.lo) = q11EdgeS004G003082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P02AtanValue_exact : atanI q11EdgeS004G003082P02AtanArgument = q11EdgeS004G003082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P02AtanArgument q11EdgeS004G003082P02AtanMagnitude q11EdgeS004G003082P02AtanPositive q11EdgeS004G003082P02AtanValue
    q11EdgeS004G003082P02AtanMagnitude_exact q11EdgeS004G003082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P02AtanArgument = N3.frac (371557185890561736709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (371557185890561736709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371557185890561736709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P02AtanPositive.lo = N3.frac (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_767f9a68db6ea33f
  have hBridge10 : q11EdgeS004G003082P02AtanPositive.hi = N3.frac (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4047a7dc1e12c17f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1369664300891 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 178173320083091554384306654559813419653590566347913728088134751874517738265953434223875031904935060181564985603477396453394764923675328989695297048720551962030907857043456 rfl
  have hInt13 : (2242171301008710550659292551860721888273941970397488047630973746429644086503561022771942767161866729663710106726403247259374896862255504607770681450684700538505000215047431 : Int) * 1099511627776 < ((1369664300891 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1621751972063901982416769149805411236249713156357284678189634531278440597415791747962610579775000886581883387034778748549171047101585993399064267468655448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P02AtanPositive.lo) = N3.frac (1369664300891) 1099511627776 := root129_rdn_cert (1369664300891 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1369664300893 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179926951718061326095906307508330392200437773159005469326757354375557180022313883759490248635798718388034379657017962243217497408021327364931479728795942237953751030693887 rfl
  have hInt17 : (2242171301010349168094768198885038051659492416096652086636597645920387940075231136093829537617944832559928221714563040985576026683741523148106187091921219604071837186200313 : Int) * 1099511627776 ≤ (1369664300893 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1619998340428932210705169496856894263702865949546192936951011928777401155659431298426995363044137228375413992981238182759348314617239995023828084788580057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G003082P02AtanPositive.hi) = N3.frac (1369664300893) 1099511627776 := root129_rup_cert (1369664300893 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P02AtanValue.lo = N3.frac (1369664300891) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082P02AtanValue.hi = N3.frac (1369664300893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1369664300891 : Int) * 1099511627776 = (1369664300891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P02AtanPositive.lo) = q11EdgeS004G003082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1369664300893 : Int) * 1099511627776 = (1369664300893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P02AtanPositive.hi) = q11EdgeS004G003082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P02 : EV := ⟨⟨((39813867385 : Rat) / 1099511627776), ((19906933695 : Rat) / 549755813888)⟩, ⟨((330448123081 : Rat) / 549755813888), ((1321792492327 : Rat) / 2199023255552)⟩, ⟨((1369664300891 : Rat) / 1099511627776), ((1369664300893 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082P02AtU_exact : edge q11EdgeS004G003082P02U q11EdgeS004G003082Y = q11EdgeS004G003082P02 := by
  refine q11Edge082_exact q11EdgeS004G003082P02U q11EdgeS004G003082Y q11EdgeS004G003082P02LogArgument q11EdgeS004G003082P02AtanArgument q11EdgeS004G003082P02LogValue q11EdgeS004G003082P02AtanValue q11EdgeS004G003082P02
    q11EdgeS004G003082P02LogArgument_exact q11EdgeS004G003082P02AtanArgument_exact q11EdgeS004G003082P02LogValue_exact q11EdgeS004G003082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P02U = N3.frac (371557185890561736709) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (371557185890561736709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371557185890561736709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P02LogValue.lo = N3.frac (330448123081) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G003082P02LogValue.hi = N3.frac (1321792492327) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (330448123081 : Int) * (549755813888 : Int) = (330448123081 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) = N3.frac (330448123081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1321792492327 : Int) * (2199023255552 : Int) = (1321792492327 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) = N3.frac (1321792492327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P02AtanValue.lo = N3.frac (1369664300891) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082P02AtanValue.hi = N3.frac (1369664300893) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((330448123081 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-219307690807 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) - (1 : Rat)) = N3.frac (-219307690807) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (371557185890561736709 : Int) * (-219307690807 : Int) * (118171977271626395475289047040000 : Int) = (-81485348440406336293722313734163 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) - (1 : Rat))) = N3.frac (-81485348440406336293722313734163) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1369664300891 : Int) * (369287428973832485860278272 : Int) = (268013796856527572277046875 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.lo) = N3.frac (268013796856527572277046875) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-81485348440406336293722313734163 : Int) * 369287428973832485860278272 + (268013796856527572277046875 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (4279066553682486834932686265837 : Int) * 118171977271626395475289047040000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.lo)) = N3.frac (4279066553682486834932686265837) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1321792492327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-877230763225 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) - (1 : Rat)) = N3.frac (-877230763225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18907516363460223276046247526400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (371557185890561736709 : Int) * (-877230763225 : Int) * (18907516363460223276046247526400 : Int) = (-13037655750420426944688702789061 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) - (1 : Rat))) = N3.frac (-13037655750420426944688702789061) (18907516363460223276046247526400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1369664300893 : Int) * (369287428973832485860278272 : Int) = (268013796856918929190828125 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.hi) = N3.frac (268013796856918929190828125) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18907516363460223276046247526400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (18907516363460223276046247526400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13037655750420426944688702789061 : Int) * 369287428973832485860278272 + (268013796856918929190828125 : Int) * 18907516363460223276046247526400) * (18907516363460223276046247526400 : Int) = (684650648653822229881697210939 : Int) * 18907516363460223276046247526400 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.hi)) = N3.frac (684650648653822229881697210939) (18907516363460223276046247526400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (39813867385 : Int) * 118171977271626395475289047040000 ≤ (4279066553682486834932686265837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85502154221805932145172138688512 rfl
  have hInt80 : (4279066553682486834932686265837 : Int) * 1099511627776 < ((39813867385 : Int)+1) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32669823049820463330116908351487 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.lo))) = N3.frac (39813867385) 1099511627776 := root129_rdn_cert (39813867385 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18907516363460223276046247526400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((39813867390 : Int)-1) * 18907516363460223276046247526400 < (684650648653822229881697210939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9105488412522529061940246872063 rfl
  have hInt84 : (684650648653822229881697210939 : Int) * 1099511627776 ≤ (39813867390 : Int) * 18907516363460223276046247526400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9802027950937694214106000654336 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.hi))) = N3.frac (39813867390) 1099511627776 := root129_rup_cert (39813867390 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P02.g.lo = N3.frac (39813867385) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39813867385 : Int) * 1099511627776 = (39813867385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.lo))) = q11EdgeS004G003082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P02.g.hi = N3.frac (19906933695) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39813867390 : Int) * 549755813888 = (19906933695 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P02AtanValue.hi))) = q11EdgeS004G003082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P02.l.lo = N3.frac (330448123081) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (330448123081 : Int) * 549755813888 = (330448123081 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.lo) = q11EdgeS004G003082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P02.l.hi = N3.frac (1321792492327) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1321792492327 : Int) * 2199023255552 = (1321792492327 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P02LogValue.hi) = q11EdgeS004G003082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P02.a.lo = N3.frac (1369664300891) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1369664300891 : Int) * 1099511627776 = (1369664300891 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082P02AtanValue.lo = q11EdgeS004G003082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P02.a.hi = N3.frac (1369664300893) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1369664300893 : Int) * 1099511627776 = (1369664300893 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082P02AtanValue.hi = q11EdgeS004G003082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P02_exact : edge (q11EdgeS004G003082X - pinnedEdge 2) q11EdgeS004G003082Y = q11EdgeS004G003082P02 := by
  rw [q11EdgeS004G003082P02U_exact]
  exact q11EdgeS004G003082P02AtU_exact

end Li2Lean.P0.Q11Data
end
