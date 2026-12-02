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
def q11EdgeS004G003082F00U : Rat := ((586510760343711941709 : Rat) / 214953574453150205000)
def q11EdgeS004G003082F00LogArgument : Rat := ((359678479956912102431880476553371013840681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082F00AtanArgument : Rat := ((195503586781237313903 : Rat) / 41744737470000000000)
theorem q11EdgeS004G003082F00U_exact : q11EdgeS004G003082X + frequencyEdge 0 = q11EdgeS004G003082F00U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 2 + (1 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (586510760343711941709 : Int) * 214953574453150205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G003082X + frequencyEdge 0) = N3.frac (586510760343711941709) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082F00U = N3.frac (586510760343711941709) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (586510760343711941709 : Int) * 214953574453150205000 = (586510760343711941709 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X + frequencyEdge 0) = q11EdgeS004G003082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082F00LogArgument_exact : q11EdgeS004G003082F00U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082F00LogArgument := by
  have hBridge1 : q11EdgeS004G003082F00U = N3.frac (586510760343711941709) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586510760343711941709 : Int) * (586510760343711941709 : Int) * (46205039170185988452510448291542025000000 : Int) = (343994871998959104423780476553371013840681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082F00U * q11EdgeS004G003082F00U) = N3.frac (343994871998959104423780476553371013840681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00U ^ 2) = (q11EdgeS004G003082F00U * q11EdgeS004G003082F00U) := pow_two q11EdgeS004G003082F00U
  have hBridge8 : (q11EdgeS004G003082F00U ^ 2) = N3.frac (343994871998959104423780476553371013840681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((343994871998959104423780476553371013840681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (359678479956912102431880476553371013840681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082F00U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (359678479956912102431880476553371013840681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082F00LogArgument = N3.frac (359678479956912102431880476553371013840681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359678479956912102431880476553371013840681 : Int) * 46205039170185988452510448291542025000000 = (359678479956912102431880476553371013840681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082F00U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082F00AtanArgument_exact : q11EdgeS004G003082F00U / q11EdgeS004G003082Y = q11EdgeS004G003082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G003082F00U = N3.frac (586510760343711941709) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (586510760343711941709 : Int) * 42990714890630041 * (41744737470000000000 : Int) = (195503586781237313903 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082F00U / q11EdgeS004G003082Y) = N3.frac (195503586781237313903) (41744737470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082F00AtanArgument = N3.frac (195503586781237313903) (41744737470000000000) := rfl
  have hInt10 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195503586781237313903 : Int) * 41744737470000000000 = (195503586781237313903 : Int) * 41744737470000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082F00U / q11EdgeS004G003082Y) = q11EdgeS004G003082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082F00LogK : Int := 3
def q11EdgeS004G003082F00LogDown : Rat := ((1069879709215 : Rat) / 1099511627776)
def q11EdgeS004G003082F00LogUp : Rat := ((33433740913 : Rat) / 34359738368)
def q11EdgeS004G003082F00LogY : Rat := ((-29631918561 : Rat) / 2169391336991)
theorem q11EdgeS004G003082F00LogK_exact : logRed q11EdgeS004G003082F00LogArgument = q11EdgeS004G003082F00LogK := by
  have hBridge1 : q11EdgeS004G003082F00LogArgument = N3.frac (359678479956912102431880476553371013840681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22025103986714319841683348185419602549721 : Int) * 359678479956912102431880476553371013840681 + (-171452206623082129069742569281712755833219 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082F00LogArgument.num = (359678479956912102431880476553371013840681 : Int) ∧ q11EdgeS004G003082F00LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (22025103986714319841683348185419602549721) (-171452206623082129069742569281712755833219) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 359678479956912102431880476553371013840681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (359678479956912102431880476553371013840681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 359678479956912102431880476553371013840681 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (359678479956912102431880476553371013840681 : Int) * 1 * (369640313361487907620083586332336200000000 : Int) = (359678479956912102431880476553371013840681 : Int) * 46205039170185988452510448291542025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082F00LogArgument / pow2z (3 : Int)) = N3.frac (359678479956912102431880476553371013840681) (369640313361487907620083586332336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (369640313361487907620083586332336200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369640313361487907620083586332336199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (359678479956912102431880476553371013840681 : Int) * 3 ≤ (4 : Int) * 369640313361487907620083586332336200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399525813575215323184692915669231758477957 rfl
  have hBridge42 : (q11EdgeS004G003082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (369640313361487907620083586332336200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369640313361487907620083586332336199999999 rfl
  have hInt45 : (2 : Int) * 369640313361487907620083586332336200000000 ≤ (359678479956912102431880476553371013840681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339754813147760492055474256995440641522043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G003082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 359678479956912102431880476553371013840681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G003082F00LogDown_exact : rdn (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK) = q11EdgeS004G003082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogArgument = N3.frac (359678479956912102431880476553371013840681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369640313361487907620083586332336200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359678479956912102431880476553371013840681 : Int) * 1 * (369640313361487907620083586332336200000000 : Int) = (359678479956912102431880476553371013840681 : Int) * 46205039170185988452510448291542025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK) = N3.frac (359678479956912102431880476553371013840681) (369640313361487907620083586332336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (369640313361487907620083586332336200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1069879709215 : Int) * 369640313361487907620083586332336200000000 ≤ (359678479956912102431880476553371013840681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91654303117540892637363560404508838355456 rfl
  have hInt18 : (359678479956912102431880476553371013840681 : Int) * 1099511627776 < ((1069879709215 : Int)+1) * 369640313361487907620083586332336200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277986010243947014982720025927827361644543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK)) = N3.frac (1069879709215) 1099511627776 := root129_rdn_cert (1069879709215 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F00LogDown = N3.frac (1069879709215) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069879709215 : Int) * 1099511627776 = (1069879709215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK)) = q11EdgeS004G003082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F00LogUp_exact : rup (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK) = q11EdgeS004G003082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogArgument = N3.frac (359678479956912102431880476553371013840681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369640313361487907620083586332336200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359678479956912102431880476553371013840681 : Int) * 1 * (369640313361487907620083586332336200000000 : Int) = (359678479956912102431880476553371013840681 : Int) * 46205039170185988452510448291542025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK) = N3.frac (359678479956912102431880476553371013840681) (369640313361487907620083586332336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (369640313361487907620083586332336200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1069879709216 : Int)-1) * 369640313361487907620083586332336200000000 < (359678479956912102431880476553371013840681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91654303117540892637363560404508838355455 rfl
  have hInt18 : (359678479956912102431880476553371013840681 : Int) * 1099511627776 ≤ (1069879709216 : Int) * 369640313361487907620083586332336200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277986010243947014982720025927827361644544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK)) = N3.frac (1069879709216) 1099511627776 := root129_rup_cert (1069879709216 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F00LogUp = N3.frac (33433740913) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069879709216 : Int) * 34359738368 = (33433740913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082F00LogArgument / pow2z q11EdgeS004G003082F00LogK)) = q11EdgeS004G003082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F00LogY_exact : logCoordinate q11EdgeS004G003082F00LogDown = q11EdgeS004G003082F00LogY := by
  have hBridge1 : q11EdgeS004G003082F00LogDown = N3.frac (1069879709215) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1069879709215 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-29631918561 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082F00LogDown - (1 : Rat)) = N3.frac (-29631918561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1069879709215 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2169391336991 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082F00LogDown + (1 : Rat)) = N3.frac (2169391336991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29631918561 : Int) * 1099511627776 * (2169391336991 : Int) = (-29631918561 : Int) * 1099511627776 * (2169391336991 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082F00LogDown - (1 : Rat)) / (q11EdgeS004G003082F00LogDown + (1 : Rat))) = N3.frac (-29631918561) (2169391336991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082F00LogDown = ((q11EdgeS004G003082F00LogDown - (1 : Rat)) / (q11EdgeS004G003082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082F00LogDown = N3.frac (-29631918561) (2169391336991) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt23 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29631918561 : Int) * 2169391336991 = (-29631918561 : Int) * 2169391336991 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082F00LogDown = q11EdgeS004G003082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082F00LogH0 : Rat := ((126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596 : Rat) / 126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055)
def q11EdgeS004G003082F00LogH1 : Rat := ((26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263 : Rat) / 80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965)
def q11EdgeS004G003082F00LogH2 : Rat := ((1146774362628829536287616047922902136609218524750086593784175620700764154016 : Rat) / 5733107680367501576734340878446759701850217911741787071423236193583144939255)
def q11EdgeS004G003082F00LogH3 : Rat := ((243672947828207859651454446614159030531435333110711 : Rat) / 1705463116168245037330641563238272182397235439221197)
def q11EdgeS004G003082F00LogH4 : Rat := ((51776748958506035401071380 : Rat) / 465919618528148253968474019)
def q11EdgeS004G003082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F00LogP1 : Rat := ((878050597605736310721 : Rat) / 4706258773011598524934081)
def q11EdgeS004G003082F00LogP2 : Rat := ((770972851955790667873219578999887859539841 : Rat) / 22148871638548636848449890431665872498665395314561)
def q11EdgeS004G003082F00LogP3 : Rat := ((676953173397580864542857520203024845141746414245457732054935361 : Rat) / 104238321461227301395169834153577449124549416577123401298604294428784453441)
def q11EdgeS004G003082F00LogP4 : Rat := ((594399138452845514252356211534661680961473981251697279437076196069360804672266305281 : Rat) / 490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721)
def q11EdgeS004G003082F00LogP5 : Rat := ((521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601 : Rat) / 2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401)
def q11EdgeS004G003082F00LogP6 : Rat := ((458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321 : Rat) / 10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481)
theorem q11EdgeS004G003082F00LogH6_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 6 0 = q11EdgeS004G003082F00LogH6 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082F00LogH5_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 5 1 = q11EdgeS004G003082F00LogH5 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878050597605736310721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4706258773011598524934081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH6)) = q11EdgeS004G003082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 5 0 q11EdgeS004G003082F00LogH6 q11EdgeS004G003082F00LogH5 q11EdgeS004G003082F00LogH6_exact hBridge32
theorem q11EdgeS004G003082F00LogH4_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 4 2 = q11EdgeS004G003082F00LogH4 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH4 = N3.frac (51776748958506035401071380) (465919618528148253968474019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51768846503127583774274891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878050597605736310721 : Int) * (1 : Int) * (51768846503127583774274891 : Int) = (878050597605736310721 : Int) * 4706258773011598524934081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH5) = N3.frac (878050597605736310721) (51768846503127583774274891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51768846503127583774274891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465919618528148253968474019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51768846503127583774274891 + (878050597605736310721 : Int) * 9) * (465919618528148253968474019 : Int) = (51776748958506035401071380 : Int) * 9 * 51768846503127583774274891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH5)) = N3.frac (51776748958506035401071380) (465919618528148253968474019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465919618528148253968474019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465919618528148253968474019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51776748958506035401071380 : Int) * 465919618528148253968474019 = (51776748958506035401071380 : Int) * 465919618528148253968474019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH5)) = q11EdgeS004G003082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 4 1 q11EdgeS004G003082F00LogH5 q11EdgeS004G003082F00LogH4 q11EdgeS004G003082F00LogH5_exact hBridge32
theorem q11EdgeS004G003082F00LogH3_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 3 3 = q11EdgeS004G003082F00LogH3 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH3 = N3.frac (243672947828207859651454446614159030531435333110711) (1705463116168245037330641563238272182397235439221197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F00LogH4 = N3.frac (51776748958506035401071380) (465919618528148253968474019) := rfl
  have hInt19 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (465919618528148253968474019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243637588024035005332948794748324597485319348460171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878050597605736310721 : Int) * (51776748958506035401071380 : Int) * (243637588024035005332948794748324597485319348460171 : Int) = (5051400596122045500807409404919006587997807220 : Int) * 4706258773011598524934081 * 465919618528148253968474019 := rfl
  have hBridge23 : ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH4) = N3.frac (5051400596122045500807409404919006587997807220) (243637588024035005332948794748324597485319348460171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243637588024035005332948794748324597485319348460171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1705463116168245037330641563238272182397235439221197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243637588024035005332948794748324597485319348460171 + (5051400596122045500807409404919006587997807220 : Int) * 7) * (1705463116168245037330641563238272182397235439221197 : Int) = (243672947828207859651454446614159030531435333110711 : Int) * 7 * 243637588024035005332948794748324597485319348460171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH4)) = N3.frac (243672947828207859651454446614159030531435333110711) (1705463116168245037330641563238272182397235439221197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1705463116168245037330641563238272182397235439221197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1705463116168245037330641563238272182397235439221197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243672947828207859651454446614159030531435333110711 : Int) * 1705463116168245037330641563238272182397235439221197 = (243672947828207859651454446614159030531435333110711 : Int) * 1705463116168245037330641563238272182397235439221197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH4)) = q11EdgeS004G003082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 3 2 q11EdgeS004G003082F00LogH4 q11EdgeS004G003082F00LogH3 q11EdgeS004G003082F00LogH4_exact hBridge32
theorem q11EdgeS004G003082F00LogH2_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 2 4 = q11EdgeS004G003082F00LogH2 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH2 = N3.frac (1146774362628829536287616047922902136609218524750086593784175620700764154016) (5733107680367501576734340878446759701850217911741787071423236193583144939255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F00LogH3 = N3.frac (243672947828207859651454446614159030531435333110711) (1705463116168245037330641563238272182397235439221197) := rfl
  have hInt19 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1705463116168245037330641563238272182397235439221197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1146621536073500315346868175689351940370043582348357414284647238716628987851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878050597605736310721 : Int) * (243672947828207859651454446614159030531435333110711 : Int) * (1146621536073500315346868175689351940370043582348357414284647238716628987851 : Int) = (30565311065844188149574446710039247834988480345835899905676396827033233 : Int) * 4706258773011598524934081 * 1705463116168245037330641563238272182397235439221197 := rfl
  have hBridge23 : ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH3) = N3.frac (30565311065844188149574446710039247834988480345835899905676396827033233) (1146621536073500315346868175689351940370043582348357414284647238716628987851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1146621536073500315346868175689351940370043582348357414284647238716628987851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5733107680367501576734340878446759701850217911741787071423236193583144939255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1146621536073500315346868175689351940370043582348357414284647238716628987851 + (30565311065844188149574446710039247834988480345835899905676396827033233 : Int) * 5) * (5733107680367501576734340878446759701850217911741787071423236193583144939255 : Int) = (1146774362628829536287616047922902136609218524750086593784175620700764154016 : Int) * 5 * 1146621536073500315346868175689351940370043582348357414284647238716628987851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH3)) = N3.frac (1146774362628829536287616047922902136609218524750086593784175620700764154016) (5733107680367501576734340878446759701850217911741787071423236193583144939255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5733107680367501576734340878446759701850217911741787071423236193583144939255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5733107680367501576734340878446759701850217911741787071423236193583144939255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1146774362628829536287616047922902136609218524750086593784175620700764154016 : Int) * 5733107680367501576734340878446759701850217911741787071423236193583144939255 = (1146774362628829536287616047922902136609218524750086593784175620700764154016 : Int) * 5733107680367501576734340878446759701850217911741787071423236193583144939255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH3)) = q11EdgeS004G003082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 2 3 q11EdgeS004G003082F00LogH3 q11EdgeS004G003082F00LogH2 q11EdgeS004G003082F00LogH3_exact hBridge32
theorem q11EdgeS004G003082F00LogH1_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 1 5 = q11EdgeS004G003082F00LogH1 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH1 = N3.frac (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263) (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F00LogH2 = N3.frac (1146774362628829536287616047922902136609218524750086593784175620700764154016) (5733107680367501576734340878446759701850217911741787071423236193583144939255) := rfl
  have hInt19 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5733107680367501576734340878446759701850217911741787071423236193583144939255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26981488317349729751977838200605736794855888066301095461502103328470274503910426473626765267624249655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878050597605736310721 : Int) * (1146774362628829536287616047922902136609218524750086593784175620700764154016 : Int) * (26981488317349729751977838200605736794855888066301095461502103328470274503910426473626765267624249655 : Int) = (1006925914425181135396787852970742570251272956633469191134899574753259434783579862911174476005536 : Int) * 4706258773011598524934081 * 5733107680367501576734340878446759701850217911741787071423236193583144939255 := rfl
  have hBridge23 : ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH2) = N3.frac (1006925914425181135396787852970742570251272956633469191134899574753259434783579862911174476005536) (26981488317349729751977838200605736794855888066301095461502103328470274503910426473626765267624249655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26981488317349729751977838200605736794855888066301095461502103328470274503910426473626765267624249655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26981488317349729751977838200605736794855888066301095461502103328470274503910426473626765267624249655 + (1006925914425181135396787852970742570251272956633469191134899574753259434783579862911174476005536 : Int) * 3) * (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 : Int) = (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263 : Int) * 3 * 26981488317349729751977838200605736794855888066301095461502103328470274503910426473626765267624249655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH2)) = N3.frac (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263) (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263 : Int) * 80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 = (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263 : Int) * 80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH2)) = q11EdgeS004G003082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 1 4 q11EdgeS004G003082F00LogH2 q11EdgeS004G003082F00LogH1 q11EdgeS004G003082F00LogH2_exact hBridge32
theorem q11EdgeS004G003082F00LogH0_exact : hsum (q11EdgeS004G003082F00LogY ^ 2) 0 6 = q11EdgeS004G003082F00LogH0 := by
  have hBridge1 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt2 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge6 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge8 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F00LogH0 = N3.frac (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596) (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F00LogH1 = N3.frac (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263) (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965) := rfl
  have hInt19 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (878050597605736310721 : Int) * (26984509095093005295384028564164649022566641885170995869075508027194534282214777213215498791052266263 : Int) * (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) = (7897921445681280018671671605676087064641227901898978233270585072441260809002429916723467332406104831219981474211931168541 : Int) * 4706258773011598524934081 * 80944464952049189255933514601817210384567664198903286384506309985410823511731279420880295802872748965 := rfl
  have hBridge23 : ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH1) = N3.frac (7897921445681280018671671605676087064641227901898978233270585072441260809002429916723467332406104831219981474211931168541) (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 + (7897921445681280018671671605676087064641227901898978233270585072441260809002429916723467332406104831219981474211931168541 : Int) * 1) * (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) = (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596 : Int) * 1 * 126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH1)) = N3.frac (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596) (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596 : Int) * 126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 = (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596 : Int) * 126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F00LogY ^ 2) * q11EdgeS004G003082F00LogH1)) = q11EdgeS004G003082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 0 5 q11EdgeS004G003082F00LogH1 q11EdgeS004G003082F00LogH0 q11EdgeS004G003082F00LogH1_exact hBridge32
theorem q11EdgeS004G003082F00LogP0_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F00LogP0 := by
  have hBridge1 : q11EdgeS004G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082F00LogP1_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F00LogP1 := by
  have hBridge1 : q11EdgeS004G003082F00LogP1 = N3.frac (878050597605736310721) (4706258773011598524934081) := rfl
  have hBridge2 : q11EdgeS004G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt4 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge8 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge10 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (878050597605736310721 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 1 * 4706258773011598524934081 := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogP0 * (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (878050597605736310721 : Int) * 4706258773011598524934081 = (878050597605736310721 : Int) * 4706258773011598524934081 := rfl
  have hBridge19 : (q11EdgeS004G003082F00LogP0 * (q11EdgeS004G003082F00LogY ^ 2)) = q11EdgeS004G003082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 0 q11EdgeS004G003082F00LogP0 q11EdgeS004G003082F00LogP1 q11EdgeS004G003082F00LogP0_exact hBridge19
theorem q11EdgeS004G003082F00LogP2_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F00LogP2 := by
  have hBridge1 : q11EdgeS004G003082F00LogP2 = N3.frac (770972851955790667873219578999887859539841) (22148871638548636848449890431665872498665395314561) := rfl
  have hBridge2 : q11EdgeS004G003082F00LogP1 = N3.frac (878050597605736310721) (4706258773011598524934081) := rfl
  have hBridge3 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt4 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge8 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge10 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge9.trans hBridge8
  have hInt11 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22148871638548636848449890431665872498665395314561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878050597605736310721 : Int) * (878050597605736310721 : Int) * (22148871638548636848449890431665872498665395314561 : Int) = (770972851955790667873219578999887859539841 : Int) * 4706258773011598524934081 * 4706258773011598524934081 := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogP1 * (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (770972851955790667873219578999887859539841) (22148871638548636848449890431665872498665395314561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22148871638548636848449890431665872498665395314561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22148871638548636848449890431665872498665395314561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (770972851955790667873219578999887859539841 : Int) * 22148871638548636848449890431665872498665395314561 = (770972851955790667873219578999887859539841 : Int) * 22148871638548636848449890431665872498665395314561 := rfl
  have hBridge19 : (q11EdgeS004G003082F00LogP1 * (q11EdgeS004G003082F00LogY ^ 2)) = q11EdgeS004G003082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 1 q11EdgeS004G003082F00LogP1 q11EdgeS004G003082F00LogP2 q11EdgeS004G003082F00LogP1_exact hBridge19
theorem q11EdgeS004G003082F00LogP3_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F00LogP3 := by
  have hBridge1 : q11EdgeS004G003082F00LogP3 = N3.frac (676953173397580864542857520203024845141746414245457732054935361) (104238321461227301395169834153577449124549416577123401298604294428784453441) := rfl
  have hBridge2 : q11EdgeS004G003082F00LogP2 = N3.frac (770972851955790667873219578999887859539841) (22148871638548636848449890431665872498665395314561) := rfl
  have hBridge3 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt4 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge8 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge10 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge9.trans hBridge8
  have hInt11 : (22148871638548636848449890431665872498665395314561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104238321461227301395169834153577449124549416577123401298604294428784453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (770972851955790667873219578999887859539841 : Int) * (878050597605736310721 : Int) * (104238321461227301395169834153577449124549416577123401298604294428784453441 : Int) = (676953173397580864542857520203024845141746414245457732054935361 : Int) * 22148871638548636848449890431665872498665395314561 * 4706258773011598524934081 := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogP2 * (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (676953173397580864542857520203024845141746414245457732054935361) (104238321461227301395169834153577449124549416577123401298604294428784453441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104238321461227301395169834153577449124549416577123401298604294428784453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104238321461227301395169834153577449124549416577123401298604294428784453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (676953173397580864542857520203024845141746414245457732054935361 : Int) * 104238321461227301395169834153577449124549416577123401298604294428784453441 = (676953173397580864542857520203024845141746414245457732054935361 : Int) * 104238321461227301395169834153577449124549416577123401298604294428784453441 := rfl
  have hBridge19 : (q11EdgeS004G003082F00LogP2 * (q11EdgeS004G003082F00LogY ^ 2)) = q11EdgeS004G003082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 2 q11EdgeS004G003082F00LogP2 q11EdgeS004G003082F00LogP3 q11EdgeS004G003082F00LogP2_exact hBridge19
theorem q11EdgeS004G003082F00LogP4_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F00LogP4 := by
  have hBridge1 : q11EdgeS004G003082F00LogP4 = N3.frac (594399138452845514252356211534661680961473981251697279437076196069360804672266305281) (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721) := rfl
  have hBridge2 : q11EdgeS004G003082F00LogP3 = N3.frac (676953173397580864542857520203024845141746414245457732054935361) (104238321461227301395169834153577449124549416577123401298604294428784453441) := rfl
  have hBridge3 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt4 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge8 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge10 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge9.trans hBridge8
  have hInt11 : (104238321461227301395169834153577449124549416577123401298604294428784453441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (676953173397580864542857520203024845141746414245457732054935361 : Int) * (878050597605736310721 : Int) * (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 : Int) = (594399138452845514252356211534661680961473981251697279437076196069360804672266305281 : Int) * 104238321461227301395169834153577449124549416577123401298604294428784453441 * 4706258773011598524934081 := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogP3 * (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (594399138452845514252356211534661680961473981251697279437076196069360804672266305281) (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594399138452845514252356211534661680961473981251697279437076196069360804672266305281 : Int) * 490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 = (594399138452845514252356211534661680961473981251697279437076196069360804672266305281 : Int) * 490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 := rfl
  have hBridge19 : (q11EdgeS004G003082F00LogP3 * (q11EdgeS004G003082F00LogY ^ 2)) = q11EdgeS004G003082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 3 q11EdgeS004G003082F00LogP3 q11EdgeS004G003082F00LogP4 q11EdgeS004G003082F00LogP3_exact hBridge19
theorem q11EdgeS004G003082F00LogP5_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F00LogP5 := by
  have hBridge1 : q11EdgeS004G003082F00LogP5 = N3.frac (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601) (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401) := rfl
  have hBridge2 : q11EdgeS004G003082F00LogP4 = N3.frac (594399138452845514252356211534661680961473981251697279437076196069360804672266305281) (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721) := rfl
  have hBridge3 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt4 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge8 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge10 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge9.trans hBridge8
  have hInt11 : (490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594399138452845514252356211534661680961473981251697279437076196069360804672266305281 : Int) * (878050597605736310721 : Int) * (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 : Int) = (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601 : Int) * 490572514860904177308687967283740668997379783023656281118220060517641354616553208611395732138622721 * 4706258773011598524934081 := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogP4 * (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601) (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601 : Int) * 2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 = (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601 : Int) * 2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 := rfl
  have hBridge19 : (q11EdgeS004G003082F00LogP4 * (q11EdgeS004G003082F00LogY ^ 2)) = q11EdgeS004G003082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 4 q11EdgeS004G003082F00LogP4 q11EdgeS004G003082F00LogP5 q11EdgeS004G003082F00LogP4_exact hBridge19
theorem q11EdgeS004G003082F00LogP6_exact : (q11EdgeS004G003082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F00LogP6 := by
  have hBridge1 : q11EdgeS004G003082F00LogP6 = N3.frac (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321) (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481) := rfl
  have hBridge2 : q11EdgeS004G003082F00LogP5 = N3.frac (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601) (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401) := rfl
  have hBridge3 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hInt4 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge8 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge10 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge9.trans hBridge8
  have hInt11 : (2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521912518734855801360220909822444251317779995478511177010635609658918458620906873941784794023950459217601 : Int) * (878050597605736310721 : Int) * (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 : Int) = (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321 : Int) * 2308761201862493076716949294164644811367535963995424772737433585006560851364141017071971869501092150569029856828240653854401 * 4706258773011598524934081 := rfl
  have hBridge15 : (q11EdgeS004G003082F00LogP5 * (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321) (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321 : Int) * 10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 = (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321 : Int) * 10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 := rfl
  have hBridge19 : (q11EdgeS004G003082F00LogP5 * (q11EdgeS004G003082F00LogY ^ 2)) = q11EdgeS004G003082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00LogY ^ 2) 5 q11EdgeS004G003082F00LogP5 q11EdgeS004G003082F00LogP6 q11EdgeS004G003082F00LogP5_exact hBridge19
def q11EdgeS004G003082F00LogPositive : QI := ⟨((564082905615 : Rat) / 274877906944), ((1128165811231 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082F00LogPositive_exact : logPos q11EdgeS004G003082F00LogArgument q11EdgeS004G003082F00LogK = q11EdgeS004G003082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082F00LogArgument q11EdgeS004G003082F00LogK q11EdgeS004G003082F00LogDown q11EdgeS004G003082F00LogUp q11EdgeS004G003082F00LogY q11EdgeS004G003082F00LogH0 q11EdgeS004G003082F00LogP6 q11EdgeS004G003082F00LogPositive
    q11EdgeS004G003082F00LogDown_exact q11EdgeS004G003082F00LogUp_exact q11EdgeS004G003082F00LogY_exact q11EdgeS004G003082F00LogH0_exact q11EdgeS004G003082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F00LogDown = N3.frac (1069879709215) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082F00LogUp = N3.frac (33433740913) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G003082F00LogY = N3.frac (-29631918561) (2169391336991) := rfl
  have hBridge7 : q11EdgeS004G003082F00LogH0 = N3.frac (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596) (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055) := rfl
  have hBridge8 : q11EdgeS004G003082F00LogP6 = N3.frac (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321) (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1069879709215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069879709214 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2169391336991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2169391336990 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29631918561 : Int) * 1 < (0 : Int) * 2169391336991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29631918560 rfl
  have hBridge16 : q11EdgeS004G003082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082F00LogY) = N3.frac (29631918561) (2169391336991) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29631918561) (2169391336991))
  have hInt18 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29631918561 : Int) * (126989764023882800499450882850661140712279119247650261478792117760433288085836758368875176289892474386127862107027447893160596 : Int) * (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) = (-3762950345636302803408338685850342446593616394247180138749923462125880900632966401526744420996611928456519278088475201761805809566222356 : Int) * 2169391336991 * 126981866102437119219432211179055464625214478019748362500558847175360846825027755938958452822560068281296642125553235961992055 := rfl
  have hBridge22 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0) = N3.frac (-3762950345636302803408338685850342446593616394247180138749923462125880900632966401526744420996611928456519278088475201761805809566222356) (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3762950345636302803408338685850342446593616394247180138749923462125880900632966401526744420996611928456519278088475201761805809566222356 : Int) * (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) = (-7525900691272605606816677371700684893187232788494360277499846924251761801265932803053488841993223856913038556176950403523611619132444712 : Int) * 1 * 275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) = N3.frac (-7525900691272605606816677371700684893187232788494360277499846924251761801265932803053488841993223856913038556176950403523611619132444712) (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23571798518860676790445928645870949458348480148362578824678719270578188406075040293413698540655217977490188534349850653341302040437800135149150840464144742432671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29631918561 : Int) * (458265598973055184710811729427344566350204173700491036698450693806658122540468977625983908979057465072643350238340397888200321 : Int) * (23571798518860676790445928645870949458348480148362578824678719270578188406075040293413698540655217977490188534349850653341302040437800135149150840464144742432671 : Int) = (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * 2169391336991 * 10865627661054160206317545596305572123115392664385207397303341465843568305568297015912631172177687947520271546966877694904339861707458820697096740481 := rfl
  have hBridge32 : ((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) = N3.frac (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081) (23571798518860676790445928645870949458348480148362578824678719270578188406075040293413698540655217977490188534349850653341302040437800135149150840464144742432671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2169391336991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29631918561 : Int) * (-29631918561 : Int) * (4706258773011598524934081 : Int) = (878050597605736310721 : Int) * 2169391336991 * 2169391336991 := rfl
  have hBridge37 : (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) = N3.frac (878050597605736310721) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082F00LogY ^ 2) = (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogY) := pow_two q11EdgeS004G003082F00LogY
  have hBridge39 : (q11EdgeS004G003082F00LogY ^ 2) = N3.frac (878050597605736310721) (4706258773011598524934081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4706258773011598524934081 - (878050597605736310721 : Int) * 1) * (4706258773011598524934081 : Int) = (4705380722413992788623360 : Int) * 1 * 4706258773011598524934081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2)) = N3.frac (4705380722413992788623360) (4706258773011598524934081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23571798518860676790445928645870949458348480148362578824678719270578188406075040293413698540655217977490188534349850653341302040437800135149150840464144742432671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4706258773011598524934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23567400708885837011447890120307068286828101390697351104646734083987155369474378509611239083433502689316483519166699195231139537023622274607414834656614033653760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4705380722413992788623360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * 4706258773011598524934081 * (23567400708885837011447890120307068286828101390697351104646734083987155369474378509611239083433502689316483519166699195231139537023622274607414834656614033653760 : Int) = (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * 23571798518860676790445928645870949458348480148362578824678719270578188406075040293413698540655217977490188534349850653341302040437800135149150840464144742432671 * (4705380722413992788623360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))) = N3.frac (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081) (23567400708885837011447890120307068286828101390697351104646734083987155369474378509611239083433502689316483519166699195231139537023622274607414834656614033653760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23567400708885837011447890120307068286828101390697351104646734083987155369474378509611239083433502689316483519166699195231139537023622274607414834656614033653760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * (11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 : Int) = (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * 1 * 23567400708885837011447890120307068286828101390697351104646734083987155369474378509611239083433502689316483519166699195231139537023622274607414834656614033653760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2)))) = N3.frac (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081) (11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G003082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G003082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((33433740913 : Int) * 1099511627776 - (1069879709215 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G003082F00LogUp - q11EdgeS004G003082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1069879709215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1069879709215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1069879709215 : Int) = (1 : Int) * 1099511627776 * (1069879709215 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082F00LogUp - q11EdgeS004G003082F00LogDown) / q11EdgeS004G003082F00LogDown) = N3.frac (1) (1069879709215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7525900691272605606816677371700684893187232788494360277499846924251761801265932803053488841993223856913038556176950403523611619132444712 : Int) * 11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 - (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * 275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505) * (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) = (-3541222803151626068310821793277607907188329520077635530915056130213858365186379915241498563141325593875308068834809440377917790141929919143705767419155765806123 : Int) * 275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 * 11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) = N3.frac (-3541222803151626068310821793277607907188329520077635530915056130213858365186379915241498563141325593875308068834809440377917790141929919143705767419155765806123) (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3541222803151626068310821793277607907188329520077635530915056130213858365186379915241498563141325593875308068834809440377917790141929919143705767419155765806123 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680) * (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 : Int) = (25367493967623186176510534626551975889240095895330171257022121873608045323946398443290537219739310854447354648273471165058816368183568238979454136634151739034234802901638513093 : Int) * 129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogK : Rat) * L2.lo)) = N3.frac (25367493967623186176510534626551975889240095895330171257022121873608045323946398443290537219739310854447354648273471165058816368183568238979454136634151739034234802901638513093) (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7525900691272605606816677371700684893187232788494360277499846924251761801265932803053488841993223856913038556176950403523611619132444712 : Int) * 11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 + (13579288908077456466709585502594641356575111080815248405158953273752840566688335171760086308363867459571669703260702610019488294726058081 : Int) * 275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505) * (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) = (-3541222803151626068310523048921630203146061909196578448805211477770080429721466418269476000648858450501529346936025435293807213408458183686285338676671792528341 : Int) * 275473360277578204226950506917622590899838741201392082226470285458429711326620920897101518552734384216170373939832786649132446256169606505 * 11783700354442918505723945060153534143414050695348675552323367041993577684737189254805619541716751344658241759583349597615569768511811137303707417328307016826880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) = N3.frac (-3541222803151626068310523048921630203146061909196578448805211477770080429721466418269476000648858450501529346936025435293807213408458183686285338676671792528341) (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1069879709215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3541222803151626068310523048921630203146061909196578448805211477770080429721466418269476000648858450501529346936025435293807213408458183686285338676671792528341 : Int) * 1069879709215 + (1 : Int) * 129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680) * (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) = (-3541222803030471603203433244711744876910228483892453561239511715303670676985749044556830099393951160555833968341910839409194350394921489061750186224251813215189 : Int) * 129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 * 1069879709215 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogUp - q11EdgeS004G003082F00LogDown) / q11EdgeS004G003082F00LogDown)) = N3.frac (-3541222803030471603203433244711744876910228483892453561239511715303670676985749044556830099393951160555833968341910839409194350394921489061750186224251813215189) (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3541222803030471603203433244711744876910228483892453561239511715303670676985749044556830099393951160555833968341910839409194350394921489061750186224251813215189 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680) * (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 : Int) = (25367493967634740366716704771611797908909341731890444293636369013334368831391476528529037483653772150407595922665556373507459615579394480167815245753165880128629138149806898747 : Int) * 129620703898872103562963395661688875577554557648835431075557037461929354532109081802861814958884264791240659355416845573771267453629922510340781590611377185095680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogUp - q11EdgeS004G003082F00LogDown) / q11EdgeS004G003082F00LogDown)) + ((q11EdgeS004G003082F00LogK : Rat) * L2.hi)) = N3.frac (25367493967634740366716704771611797908909341731890444293636369013334368831391476528529037483653772150407595922665556373507459615579394480167815245753165880128629138149806898747) (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2256331622460 : Int) * 12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 ≤ (25367493967623186176510534626551975889240095895330171257022121873608045323946398443290537219739310854447354648273471165058816368183568238979454136634151739034234802901638513093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2197261065934145255912739846334638654809609823351804926750990060349990591422157302695868176258562356384088627131520983903150488086225163200350704665145048971089548416718471168 rfl
  have hInt115 : (25367493967623186176510534626551975889240095895330171257022121873608045323946398443290537219739310854447354648273471165058816368183568238979454136634151739034234802901638513093 : Int) * 1099511627776 < ((2256331622460 : Int)+1) * 12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10164332552351234493667967289980599876069845518829918770487649529143699377841785587744292094325950811115516490229246912155052966277590383821589678350618919028910451583281528831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogK : Rat) * L2.lo))) = N3.frac (2256331622460) 1099511627776 := root129_rdn_cert (2256331622460 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2256331622462 : Int)-1) * 12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 < (25367493967634740366716704771611797908909341731890444293636369013334368831391476528529037483653772150407595922665556373507459615579394480167815245753165880128629138149806898747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2539633928868418739870986453399779006626813703903401622754425297767761042166916773850641053069425773426755902030757730740530471192909329318405908709430698518164181388384796671 rfl
  have hInt119 : (25367493967634740366716704771611797908909341731890444293636369013334368831391476528529037483653772150407595922665556373507459615579394480167815245753165880128629138149806898747 : Int) * 1099511627776 ≤ (2256331622462 : Int) * 12361593618285379749580707136315238530879455342181723697238639589493689969263942890440160270584513167499605117360767896058203454363815547021940383015763968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9821959689416961009709720682915459524252641638278322074484214291725928927097026116589519217515087394072849215330010165317672983170906217703534474306333269481835818611615203328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogUp - q11EdgeS004G003082F00LogDown) / q11EdgeS004G003082F00LogDown)) + ((q11EdgeS004G003082F00LogK : Rat) * L2.hi))) = N3.frac (2256331622462) 1099511627776 := root129_rup_cert (2256331622462 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082F00LogPositive.lo = N3.frac (564082905615) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G003082F00LogPositive.hi = N3.frac (1128165811231) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2256331622460 : Int) * 274877906944 = (564082905615 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogK : Rat) * L2.lo))) = q11EdgeS004G003082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2256331622462 : Int) * 549755813888 = (1128165811231 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082F00LogY * q11EdgeS004G003082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F00LogY) * q11EdgeS004G003082F00LogP6) / ((1 : Rat) - (q11EdgeS004G003082F00LogY ^ 2))))) + ((q11EdgeS004G003082F00LogUp - q11EdgeS004G003082F00LogDown) / q11EdgeS004G003082F00LogDown)) + ((q11EdgeS004G003082F00LogK : Rat) * L2.hi))) = q11EdgeS004G003082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082F00LogValue : QI := ⟨((564082905615 : Rat) / 274877906944), ((1128165811231 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082F00LogValue_exact : logI q11EdgeS004G003082F00LogArgument = q11EdgeS004G003082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082F00LogArgument q11EdgeS004G003082F00LogK q11EdgeS004G003082F00LogPositive q11EdgeS004G003082F00LogValue q11EdgeS004G003082F00LogK_exact q11EdgeS004G003082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F00LogArgument = N3.frac (359678479956912102431880476553371013840681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (359678479956912102431880476553371013840681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359678479956912102431880476553371013840680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F00LogPositive.lo = N3.frac (564082905615) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G003082F00LogPositive.hi = N3.frac (1128165811231) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G003082F00LogValue.lo = N3.frac (564082905615) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G003082F00LogValue.hi = N3.frac (1128165811231) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (564082905615 : Int) * 274877906944 = (564082905615 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G003082F00LogPositive.lo = q11EdgeS004G003082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1128165811231 : Int) * 549755813888 = (1128165811231 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G003082F00LogPositive.hi = q11EdgeS004G003082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082F00AtanMagnitude : Rat := ((195503586781237313903 : Rat) / 41744737470000000000)
def q11EdgeS004G003082F00AtanReduced : Rat := ((41744737470000000000 : Rat) / 195503586781237313903)
def q11EdgeS004G003082F00AtanRatio : Rat := ((-28524636901237313903 : Rat) / 823759084594949255612)
def q11EdgeS004G003082F00AtanDown : Rat := ((-38073231043 : Rat) / 1099511627776)
def q11EdgeS004G003082F00AtanUp : Rat := ((-19036615521 : Rat) / 549755813888)
def q11EdgeS004G003082F00AtanIndex : Nat := 1
theorem q11EdgeS004G003082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082F00AtanArgument = q11EdgeS004G003082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082F00AtanArgument = N3.frac (195503586781237313903) (41744737470000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt5 : (0 : Int) * 41744737470000000000 ≤ (195503586781237313903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195503586781237313903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082F00AtanMagnitude = N3.frac (195503586781237313903) (41744737470000000000) := rfl
  have hInt8 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195503586781237313903 : Int) * 41744737470000000000 = (195503586781237313903 : Int) * 41744737470000000000 := rfl
  have hBridge11 : q11EdgeS004G003082F00AtanArgument = q11EdgeS004G003082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082F00AtanMagnitude = q11EdgeS004G003082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G003082F00AtanMagnitude = N3.frac (195503586781237313903) (41744737470000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt5 : (1 : Int) * 41744737470000000000 < (195503586781237313903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153758849311237313902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 41744737470000000000 * (195503586781237313903 : Int) = (41744737470000000000 : Int) * 1 * (195503586781237313903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082F00AtanMagnitude) = N3.frac (41744737470000000000) (195503586781237313903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082F00AtanReduced = N3.frac (41744737470000000000) (195503586781237313903) := rfl
  have hInt14 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (41744737470000000000 : Int) * 195503586781237313903 = (41744737470000000000 : Int) * 195503586781237313903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082F00AtanMagnitude) = q11EdgeS004G003082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082F00AtanIndex_exact : atIdx q11EdgeS004G003082F00AtanReduced = q11EdgeS004G003082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G003082F00AtanReduced = N3.frac (41744737470000000000) (195503586781237313903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (195503586781237313903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195503586781237313902 rfl
  have hInt12 : (1 : Int) * 195503586781237313903 ≤ (41744737470000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138454312978762686097 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (195503586781237313903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195503586781237313902 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (41744737470000000000 : Int) * 8 < (3 : Int) * 195503586781237313903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252552860583711941708 rfl
  have hBridge25 : q11EdgeS004G003082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082F00AtanIndex]
theorem q11EdgeS004G003082F00AtanRatio_exact : (q11EdgeS004G003082F00AtanReduced - (q11EdgeS004G003082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082F00AtanReduced * ((q11EdgeS004G003082F00AtanIndex : Rat) / 4)) = q11EdgeS004G003082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G003082F00AtanReduced = N3.frac (41744737470000000000) (195503586781237313903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (782014347124949255612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((41744737470000000000 : Int) * 4 - (1 : Int) * 195503586781237313903) * (782014347124949255612 : Int) = (-28524636901237313903 : Int) * 195503586781237313903 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082F00AtanReduced - ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-28524636901237313903) (782014347124949255612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41744737470000000000 : Int) * (1 : Int) * (195503586781237313903 : Int) = (10436184367500000000 : Int) * 195503586781237313903 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082F00AtanReduced * ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10436184367500000000) (195503586781237313903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 195503586781237313903 + (10436184367500000000 : Int) * 1) * (195503586781237313903 : Int) = (205939771148737313903 : Int) * 1 * 195503586781237313903 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082F00AtanReduced * ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (205939771148737313903) (195503586781237313903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (782014347124949255612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195503586781237313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (823759084594949255612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205939771148737313903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-28524636901237313903 : Int) * 195503586781237313903 * (823759084594949255612 : Int) = (-28524636901237313903 : Int) * 782014347124949255612 * (205939771148737313903 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F00AtanReduced - ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F00AtanReduced * ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-28524636901237313903) (823759084594949255612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082F00AtanRatio = N3.frac (-28524636901237313903) (823759084594949255612) := rfl
  have hInt35 : (823759084594949255612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (823759084594949255612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-28524636901237313903 : Int) * 823759084594949255612 = (-28524636901237313903 : Int) * 823759084594949255612 := rfl
  have hBridge38 : ((q11EdgeS004G003082F00AtanReduced - ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F00AtanReduced * ((q11EdgeS004G003082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082F00AtanDown_exact : rdn q11EdgeS004G003082F00AtanRatio = q11EdgeS004G003082F00AtanDown := by
  have hBridge1 : q11EdgeS004G003082F00AtanRatio = N3.frac (-28524636901237313903) (823759084594949255612) := rfl
  have hInt2 : 0 < (823759084594949255612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-38073231043 : Int) * 823759084594949255612 ≤ (-28524636901237313903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554889521819134593588 rfl
  have hInt4 : (-28524636901237313903 : Int) * 1099511627776 < ((-38073231043 : Int)+1) * 823759084594949255612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268869562775814662023 rfl
  have hBridge5 : (rdn q11EdgeS004G003082F00AtanRatio) = N3.frac (-38073231043) 1099511627776 := root129_rdn_cert (-38073231043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38073231043 : Int) * 1099511627776 = (-38073231043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082F00AtanRatio) = q11EdgeS004G003082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082F00AtanUp_exact : rup q11EdgeS004G003082F00AtanRatio = q11EdgeS004G003082F00AtanUp := by
  have hBridge1 : q11EdgeS004G003082F00AtanRatio = N3.frac (-28524636901237313903) (823759084594949255612) := rfl
  have hInt2 : 0 < (823759084594949255612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-38073231042 : Int)-1) * 823759084594949255612 < (-28524636901237313903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554889521819134593587 rfl
  have hInt4 : (-28524636901237313903 : Int) * 1099511627776 ≤ (-38073231042 : Int) * 823759084594949255612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268869562775814662024 rfl
  have hBridge5 : (rup q11EdgeS004G003082F00AtanRatio) = N3.frac (-38073231042) 1099511627776 := root129_rup_cert (-38073231042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F00AtanUp = N3.frac (-19036615521) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38073231042 : Int) * 549755813888 = (-19036615521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082F00AtanRatio) = q11EdgeS004G003082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082F00AtanH0 : Rat := ((8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G003082F00AtanH1 : Rat := ((2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G003082F00AtanH2 : Rat := ((1223377310546378696274896023178548953698683575187219704184953431955547801213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G003082F00AtanH3 : Rat := ((144553857848820886399138155376817884462016526195439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G003082F00AtanH4 : Rat := ((13285137877462437991957295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G003082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F00AtanP1 : Rat := ((1449570922053658867849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082F00AtanP2 : Rat := ((2101255858063494753085581447654836445886801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082F00AtanP3 : Rat := ((3045919391643752234177194809990040104510370213016070694472361049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082F00AtanP4 : Rat := ((4415276181046153607750714768111089842670857935217174101513776026423751254311306013601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082F00AtanP5 : Rat := ((6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082F00AtanP6 : Rat := ((9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082F00AtanH6_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 6 0 = q11EdgeS004G003082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082F00AtanH5_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 5 1 = q11EdgeS004G003082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1449570922053658867849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH6)) = q11EdgeS004G003082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F00AtanDown ^ 2) 5 0 q11EdgeS004G003082F00AtanH6 q11EdgeS004G003082F00AtanH5 q11EdgeS004G003082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5f36c84795923f6 : q11EdgeS004G003082F00AtanH4 = N3.frac (13285137877462437991957295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanH4_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 4 2 = q11EdgeS004G003082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH4 = N3.frac (13285137877462437991957295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5f36c84795923f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1449570922053658867849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1449570922053658867849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH5) = N3.frac (-1449570922053658867849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1449570922053658867849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285137877462437991957295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH5)) = N3.frac (13285137877462437991957295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285137877462437991957295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285137877462437991957295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH5)) = q11EdgeS004G003082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F00AtanDown ^ 2) 4 1 q11EdgeS004G003082F00AtanH5 q11EdgeS004G003082F00AtanH4 q11EdgeS004G003082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac4e409f4b4202b9 : q11EdgeS004G003082F00AtanH3 = N3.frac (144553857848820886399138155376817884462016526195439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanH3_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 3 3 = q11EdgeS004G003082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH3 = N3.frac (144553857848820886399138155376817884462016526195439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac4e409f4b4202b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F00AtanH4 = N3.frac (13285137877462437991957295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5f36c84795923f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1449570922053658867849 : Int) * (13285137877462437991957295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19257749562643214718091866013447783417256508455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH4) = N3.frac (-19257749562643214718091866013447783417256508455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19257749562643214718091866013447783417256508455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144553857848820886399138155376817884462016526195439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH4)) = N3.frac (144553857848820886399138155376817884462016526195439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144553857848820886399138155376817884462016526195439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144553857848820886399138155376817884462016526195439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH4)) = q11EdgeS004G003082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F00AtanDown ^ 2) 3 2 q11EdgeS004G003082F00AtanH4 q11EdgeS004G003082F00AtanH3 q11EdgeS004G003082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38b9d476b391d351 : q11EdgeS004G003082F00AtanH2 = N3.frac (1223377310546378696274896023178548953698683575187219704184953431955547801213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanH2_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 2 4 = q11EdgeS004G003082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH2 = N3.frac (1223377310546378696274896023178548953698683575187219704184953431955547801213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38b9d476b391d351
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F00AtanH3 = N3.frac (144553857848820886399138155376817884462016526195439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac4e409f4b4202b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1449570922053658867849 : Int) * (144553857848820886399138155376817884462016526195439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-209541069008328825265828967258715553952553069516846758663933108047540711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH3) = N3.frac (-209541069008328825265828967258715553952553069516846758663933108047540711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-209541069008328825265828967258715553952553069516846758663933108047540711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223377310546378696274896023178548953698683575187219704184953431955547801213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH3)) = N3.frac (1223377310546378696274896023178548953698683575187219704184953431955547801213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223377310546378696274896023178548953698683575187219704184953431955547801213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223377310546378696274896023178548953698683575187219704184953431955547801213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH3)) = q11EdgeS004G003082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F00AtanDown ^ 2) 2 3 q11EdgeS004G003082F00AtanH3 q11EdgeS004G003082F00AtanH2 q11EdgeS004G003082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cab9199b632ec30c : q11EdgeS004G003082F00AtanH1 = N3.frac (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanH1_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 1 5 = q11EdgeS004G003082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH1 = N3.frac (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cab9199b632ec30c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F00AtanH2 = N3.frac (1223377310546378696274896023178548953698683575187219704184953431955547801213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38b9d476b391d351
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1449570922053658867849 : Int) * (1223377310546378696274896023178548953698683575187219704184953431955547801213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1773372176068239531956432162221986131719089459508489270938188082427456977678922881493690888900837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH2) = N3.frac (-1773372176068239531956432162221986131719089459508489270938188082427456977678922881493690888900837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1773372176068239531956432162221986131719089459508489270938188082427456977678922881493690888900837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH2)) = N3.frac (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH2)) = q11EdgeS004G003082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F00AtanDown ^ 2) 1 4 q11EdgeS004G003082F00AtanH2 q11EdgeS004G003082F00AtanH1 q11EdgeS004G003082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_67217c5c047ef669 : q11EdgeS004G003082F00AtanH0 = N3.frac (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanH0_exact : hsum (-q11EdgeS004G003082F00AtanDown ^ 2) 0 6 = q11EdgeS004G003082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge8 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (-1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F00AtanH0 = N3.frac (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67217c5c047ef669
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F00AtanH1 = N3.frac (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cab9199b632ec30c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1449570922053658867849 : Int) * (2465291654312582905634293638463610706234404633862425460017894868952236326298960912395027519522844443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3573615096473080837809743501397717834754057343510241973900031119891875639423360839548314456554323867056881023503521013107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH1) = N3.frac (-3573615096473080837809743501397717834754057343510241973900031119891875639423360839548314456554323867056881023503521013107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3573615096473080837809743501397717834754057343510241973900031119891875639423360839548314456554323867056881023503521013107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH1)) = N3.frac (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F00AtanDown ^ 2)) * q11EdgeS004G003082F00AtanH1)) = q11EdgeS004G003082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F00AtanDown ^ 2) 0 5 q11EdgeS004G003082F00AtanH1 q11EdgeS004G003082F00AtanH0 q11EdgeS004G003082F00AtanH1_exact hBridge33
theorem q11EdgeS004G003082F00AtanP0_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecfc13e767b3dc07 : q11EdgeS004G003082F00AtanP1 = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanP1_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP1 = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecfc13e767b3dc07
  have hBridge2 : q11EdgeS004G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge10 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1449570922053658867849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00AtanP0 * (q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1449570922053658867849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1449570922053658867849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F00AtanP0 * (q11EdgeS004G003082F00AtanDown ^ 2)) = q11EdgeS004G003082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00AtanDown ^ 2) 0 q11EdgeS004G003082F00AtanP0 q11EdgeS004G003082F00AtanP1 q11EdgeS004G003082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d37ca5da095bd630 : q11EdgeS004G003082F00AtanP2 = N3.frac (2101255858063494753085581447654836445886801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanP2_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP2 = N3.frac (2101255858063494753085581447654836445886801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d37ca5da095bd630
  have hBridge2 : q11EdgeS004G003082F00AtanP1 = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecfc13e767b3dc07
  have hBridge3 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge10 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1449570922053658867849 : Int) * (1449570922053658867849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2101255858063494753085581447654836445886801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00AtanP1 * (q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (2101255858063494753085581447654836445886801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2101255858063494753085581447654836445886801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2101255858063494753085581447654836445886801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F00AtanP1 * (q11EdgeS004G003082F00AtanDown ^ 2)) = q11EdgeS004G003082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00AtanDown ^ 2) 1 q11EdgeS004G003082F00AtanP1 q11EdgeS004G003082F00AtanP2 q11EdgeS004G003082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5072b65241ef85d3 : q11EdgeS004G003082F00AtanP3 = N3.frac (3045919391643752234177194809990040104510370213016070694472361049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanP3_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP3 = N3.frac (3045919391643752234177194809990040104510370213016070694472361049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5072b65241ef85d3
  have hBridge2 : q11EdgeS004G003082F00AtanP2 = N3.frac (2101255858063494753085581447654836445886801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d37ca5da095bd630
  have hBridge3 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge10 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2101255858063494753085581447654836445886801 : Int) * (1449570922053658867849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3045919391643752234177194809990040104510370213016070694472361049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00AtanP2 * (q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (3045919391643752234177194809990040104510370213016070694472361049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3045919391643752234177194809990040104510370213016070694472361049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3045919391643752234177194809990040104510370213016070694472361049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F00AtanP2 * (q11EdgeS004G003082F00AtanDown ^ 2)) = q11EdgeS004G003082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00AtanDown ^ 2) 2 q11EdgeS004G003082F00AtanP2 q11EdgeS004G003082F00AtanP3 q11EdgeS004G003082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6acbd0cc8a64c8a7 : q11EdgeS004G003082F00AtanP4 = N3.frac (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanP4_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP4 = N3.frac (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6acbd0cc8a64c8a7
  have hBridge2 : q11EdgeS004G003082F00AtanP3 = N3.frac (3045919391643752234177194809990040104510370213016070694472361049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5072b65241ef85d3
  have hBridge3 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge10 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3045919391643752234177194809990040104510370213016070694472361049 : Int) * (1449570922053658867849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00AtanP3 * (q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F00AtanP3 * (q11EdgeS004G003082F00AtanDown ^ 2)) = q11EdgeS004G003082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00AtanDown ^ 2) 3 q11EdgeS004G003082F00AtanP3 q11EdgeS004G003082F00AtanP4 q11EdgeS004G003082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a6f9e622185ad9d0 : q11EdgeS004G003082F00AtanP5 = N3.frac (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanP5_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP5 = N3.frac (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6f9e622185ad9d0
  have hBridge2 : q11EdgeS004G003082F00AtanP4 = N3.frac (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6acbd0cc8a64c8a7
  have hBridge3 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge10 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4415276181046153607750714768111089842670857935217174101513776026423751254311306013601 : Int) * (1449570922053658867849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00AtanP4 * (q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F00AtanP4 * (q11EdgeS004G003082F00AtanDown ^ 2)) = q11EdgeS004G003082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00AtanDown ^ 2) 4 q11EdgeS004G003082F00AtanP4 q11EdgeS004G003082F00AtanP5 q11EdgeS004G003082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9933822994e9680f : q11EdgeS004G003082F00AtanP6 = N3.frac (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanP6_exact : (q11EdgeS004G003082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G003082F00AtanP6 = N3.frac (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9933822994e9680f
  have hBridge2 : q11EdgeS004G003082F00AtanP5 = N3.frac (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6f9e622185ad9d0
  have hBridge3 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38073231043 : Int) * (-38073231043 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1449570922053658867849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F00AtanDown ^ 2) = (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanDown) := pow_two q11EdgeS004G003082F00AtanDown
  have hBridge10 : (q11EdgeS004G003082F00AtanDown ^ 2) = N3.frac (1449570922053658867849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6400255964880630530856422907577858887542596128903017099715117258552926487065552733789684471012415055614249 : Int) * (1449570922053658867849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F00AtanP5 * (q11EdgeS004G003082F00AtanDown ^ 2)) = N3.frac (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F00AtanP5 * (q11EdgeS004G003082F00AtanDown ^ 2)) = q11EdgeS004G003082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F00AtanDown ^ 2) 5 q11EdgeS004G003082F00AtanP5 q11EdgeS004G003082F00AtanP6 q11EdgeS004G003082F00AtanP5_exact hBridge19
def q11EdgeS004G003082F00AtanSeries : QI := ⟨((-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467 : Rat) / (45045 * 2 ^ 520)), ((-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G003082F00AtanShifted : QI := ⟨((3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G003082F00AtanPositive : QI := ⟨((20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G003082F00AtanValue : QI := ⟨((747904981085 : Rat) / 549755813888), ((373952490543 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c37e1ee7becfba6e : q11EdgeS004G003082F00AtanSeries.lo = N3.frac (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61a3c7efdb14174e : q11EdgeS004G003082F00AtanSeries.hi = N3.frac (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanSeries_exact : atser q11EdgeS004G003082F00AtanRatio = q11EdgeS004G003082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082F00AtanRatio q11EdgeS004G003082F00AtanDown q11EdgeS004G003082F00AtanUp q11EdgeS004G003082F00AtanH0 q11EdgeS004G003082F00AtanP6 q11EdgeS004G003082F00AtanSeries
    q11EdgeS004G003082F00AtanDown_exact q11EdgeS004G003082F00AtanUp_exact q11EdgeS004G003082F00AtanH0_exact q11EdgeS004G003082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F00AtanDown = N3.frac (-38073231043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082F00AtanUp = N3.frac (-19036615521) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082F00AtanH0 = N3.frac (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67217c5c047ef669
  have hBridge7 : q11EdgeS004G003082F00AtanP6 = N3.frac (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9933822994e9680f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38073231043 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38073231042 rfl
  have hBridge11 : q11EdgeS004G003082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-38073231043 : Int) * (8943922212474665182319950187489038426717676514809749229984334639293452134648931378552172834659123262058347609862066543534733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-340524016826167664270535182236521328050327322080486593622084915992447669399550310068669371163645038104163304297085284873438307404316519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanH0) = N3.frac (-340524016826167664270535182236521328050327322080486593622084915992447669399550310068669371163645038104163304297085284873438307404316519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G003082F00AtanDown) = N3.frac (38073231043) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38073231043) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38073231043 : Int) * (9277624940391445707574198142474577207991592055572595663854994425709678766178064998100795774677110121602890849975120972612380401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) = N3.frac (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) / (13 : Rat)) = N3.frac (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-340524016826167664270535182236521328050327322080486593622084915992447669399550310068669371163645038104163304297085284873438307404316519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanH0) - (((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) / (13 : Rat))) = N3.frac (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-340524016826167664270535182236521328050327322080486593622084915992447669399550310068669371163645038104163304297085284873438307404316519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (353229157885822615285263060943896009793605750333218730369171166819521698906008642751362953731439782383340688827813431592146034289477988243 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5351687589820526753434012619092908679989755079136552005379427447489535524891795871702462478008610064492253150613103778734990298553198447966724895788945836315477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanH0) + (((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) / (13 : Rat))) = N3.frac (-5351687589820526753434012619092908679989755079136552005379427447489535524891795871702462478008610064492253150613103778734990298553198447966724895788945836315477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-19036615521 : Int) * 1099511627776 - (-38073231043 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G003082F00AtanUp - q11EdgeS004G003082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5351687589820526753434012619092908679989755079136552005379427447489535524891795871702462478008610064492253150613103778734990298553198447966724895788945836315477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanH0) + (((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F00AtanUp - q11EdgeS004G003082F00AtanDown)) = N3.frac (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G003082F00AtanSeries.lo = N3.frac (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c37e1ee7becfba6e
  have hBridge53 : q11EdgeS004G003082F00AtanSeries.hi = N3.frac (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61a3c7efdb14174e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanH0) - (((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) / (13 : Rat))) = q11EdgeS004G003082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G003082F00AtanDown * q11EdgeS004G003082F00AtanH0) + (((-q11EdgeS004G003082F00AtanDown) * q11EdgeS004G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F00AtanUp - q11EdgeS004G003082F00AtanDown)) = q11EdgeS004G003082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e964c3343943e201 : q11EdgeS004G003082F00AtanShifted.lo = N3.frac (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aed8b511dc2133b5 : q11EdgeS004G003082F00AtanShifted.hi = N3.frac (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanShifted_exact : atanS q11EdgeS004G003082F00AtanReduced = q11EdgeS004G003082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082F00AtanReduced q11EdgeS004G003082F00AtanRatio q11EdgeS004G003082F00AtanIndex q11EdgeS004G003082F00AtanSeries q11EdgeS004G003082F00AtanShifted
    q11EdgeS004G003082F00AtanIndex_exact q11EdgeS004G003082F00AtanRatio_exact q11EdgeS004G003082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082F00AtanSeries.lo = N3.frac (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c37e1ee7becfba6e
  have hBridge9 : q11EdgeS004G003082F00AtanSeries.hi = N3.frac (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61a3c7efdb14174e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5351687589820526755881890683241659403916628091477751353249115297298741326350152057761747851427249958759198419971981470651541272129945528900296913415028294839467 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082F00AtanSeries.lo) = N3.frac (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5351687589679907589985028749030324632773721902894106402043083821999084799645471001727326135650290876079758154772209374622626537224872993902251354977323995337557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082F00AtanSeries.hi) = N3.frac (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082F00AtanShifted.lo = N3.frac (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e964c3343943e201
  have hBridge21 : q11EdgeS004G003082F00AtanShifted.hi = N3.frac (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aed8b511dc2133b5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082F00AtanSeries.lo) = q11EdgeS004G003082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082F00AtanSeries.hi) = q11EdgeS004G003082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_42687be11313e788 : q11EdgeS004G003082F00AtanPositive.lo = N3.frac (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61e99b7adc89d726 : q11EdgeS004G003082F00AtanPositive.hi = N3.frac (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F00AtanPositive_exact : atanP q11EdgeS004G003082F00AtanMagnitude = q11EdgeS004G003082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082F00AtanMagnitude q11EdgeS004G003082F00AtanReduced q11EdgeS004G003082F00AtanShifted q11EdgeS004G003082F00AtanPositive
    q11EdgeS004G003082F00AtanReduced_exact q11EdgeS004G003082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F00AtanMagnitude = N3.frac (195503586781237313903) (41744737470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt7 : (1 : Int) * 41744737470000000000 < (195503586781237313903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153758849311237313902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082F00AtanShifted.lo = N3.frac (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e964c3343943e201
  have hBridge24 : q11EdgeS004G003082F00AtanShifted.hi = N3.frac (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aed8b511dc2133b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3101830746041720213894251005407883604938099076351738358533107114196248716372731582003586600906921485754569121666876283907469673633984586113754472548257944902673734551288004283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F00AtanShifted.hi) = N3.frac (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3101830746028309725173730342641244078022142015530370493096750265632614633686225819659852383408799604312756514453534826878330436492213098854049146621748894941350244684614222149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F00AtanShifted.lo) = N3.frac (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082F00AtanPositive.lo = N3.frac (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42687be11313e788
  have hBridge46 : q11EdgeS004G003082F00AtanPositive.hi = N3.frac (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61e99b7adc89d726
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F00AtanShifted.hi) = q11EdgeS004G003082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F00AtanShifted.lo) = q11EdgeS004G003082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082F00AtanValue_exact : atanI q11EdgeS004G003082F00AtanArgument = q11EdgeS004G003082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082F00AtanArgument q11EdgeS004G003082F00AtanMagnitude q11EdgeS004G003082F00AtanPositive q11EdgeS004G003082F00AtanValue
    q11EdgeS004G003082F00AtanMagnitude_exact q11EdgeS004G003082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F00AtanArgument = N3.frac (195503586781237313903) (41744737470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt7 : (0 : Int) * 41744737470000000000 ≤ (195503586781237313903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195503586781237313903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F00AtanPositive.lo = N3.frac (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42687be11313e788
  have hBridge10 : q11EdgeS004G003082F00AtanPositive.hi = N3.frac (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61e99b7adc89d726
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1495809962170 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 618946639747864141499650459738778092159629501245122572130705361588158092562279877686609542018732128841565596130685712231078890025863135005424020139885788872957197164899991552 rfl
  have hInt13 : (20059542232418776716078717622457514851991333737580188199354675212476368437811970070605019346792965865732107704330976810502759541825747509293349299430356999240811185180858007877 : Int) * 1099511627776 < ((1495809962170 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14126041353520306911974762529621142289000234595155862772096780606000876593342576654785080588863303147044603472521908627629940242085077618003294332386458403127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G003082F00AtanPositive.lo) = N3.frac (1495809962170) 1099511627776 := root129_rdn_cert (1495809962170 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1495809962172 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 618947009912483290894731764645653635108603826785587000873991061881067178140527189423399945476237520274886713817806034064884887387937483337182831580197210013317128443444330495 rfl
  have hInt17 : (20059542232432187204872963225190495234174662863348355666696831381522007447219613262786698737720612029836278762198728443911329624310781968252359721017420752967178266810163510971 : Int) * 1099511627776 ≤ (1495809962172 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14126040983355687762579681224714266746051260269615398343353494905707967507764329343048290185405797755611282354834788305796134244723003269671535520946146981986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G003082F00AtanPositive.hi) = N3.frac (1495809962172) 1099511627776 := root129_rup_cert (1495809962172 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082F00AtanValue.lo = N3.frac (747904981085) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082F00AtanValue.hi = N3.frac (373952490543) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1495809962170 : Int) * 549755813888 = (747904981085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082F00AtanPositive.lo) = q11EdgeS004G003082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1495809962172 : Int) * 274877906944 = (373952490543 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082F00AtanPositive.hi) = q11EdgeS004G003082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082F00 : EV := ⟨⟨((949658873881 : Rat) / 1099511627776), ((474829436943 : Rat) / 549755813888)⟩, ⟨((564082905615 : Rat) / 549755813888), ((1128165811231 : Rat) / 1099511627776)⟩, ⟨((747904981085 : Rat) / 549755813888), ((373952490543 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G003082F00AtU_exact : edge q11EdgeS004G003082F00U q11EdgeS004G003082Y = q11EdgeS004G003082F00 := by
  refine q11Edge082_exact q11EdgeS004G003082F00U q11EdgeS004G003082Y q11EdgeS004G003082F00LogArgument q11EdgeS004G003082F00AtanArgument q11EdgeS004G003082F00LogValue q11EdgeS004G003082F00AtanValue q11EdgeS004G003082F00
    q11EdgeS004G003082F00LogArgument_exact q11EdgeS004G003082F00AtanArgument_exact q11EdgeS004G003082F00LogValue_exact q11EdgeS004G003082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F00U = N3.frac (586510760343711941709) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (586510760343711941709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586510760343711941709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082F00LogValue.lo = N3.frac (564082905615) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G003082F00LogValue.hi = N3.frac (1128165811231) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (564082905615 : Int) * (549755813888 : Int) = (564082905615 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) = N3.frac (564082905615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1128165811231 : Int) * (1099511627776 : Int) = (1128165811231 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) = N3.frac (1128165811231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082F00AtanValue.lo = N3.frac (747904981085) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082F00AtanValue.hi = N3.frac (373952490543) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((564082905615 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (14327091727 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) - (1 : Rat)) = N3.frac (14327091727) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (586510760343711941709 : Int) * (14327091727 : Int) * (118171977271626395475289047040000 : Int) = (8402993462316875036530120141443 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) - (1 : Rat))) = N3.frac (8402993462316875036530120141443) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (747904981085 : Int) * (184643714486916242930139136 : Int) = (146348892599524878538828125 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.lo) = N3.frac (146348892599524878538828125) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8402993462316875036530120141443 : Int) * 184643714486916242930139136 + (146348892599524878538828125 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (102066284726012797301380120141443 : Int) * 118171977271626395475289047040000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.lo)) = N3.frac (102066284726012797301380120141443) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1128165811231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28654183455 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) - (1 : Rat)) = N3.frac (28654183455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47268790908650558190115618816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (586510760343711941709 : Int) * (28654183455 : Int) * (47268790908650558190115618816000 : Int) = (3361197385044052166680790444919 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) - (1 : Rat))) = N3.frac (3361197385044052166680790444919) (47268790908650558190115618816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (92321857243458121465069568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (373952490543 : Int) * (92321857243458121465069568 : Int) = (73174446299860278497859375 : Int) * 42990714890630041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.hi) = N3.frac (73174446299860278497859375) (92321857243458121465069568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47268790908650558190115618816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (92321857243458121465069568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47268790908650558190115618816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3361197385044052166680790444919 : Int) * 92321857243458121465069568 + (73174446299860278497859375 : Int) * 47268790908650558190115618816000) * (47268790908650558190115618816000 : Int) = (40826513890572514757584790444919 : Int) * 47268790908650558190115618816000 * 92321857243458121465069568 := rfl
  have hBridge77 : ((q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.hi)) = N3.frac (40826513890572514757584790444919) (47268790908650558190115618816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (949658873881 : Int) * 118171977271626395475289047040000 ≤ (102066284726012797301380120141443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83167350629445773064399925280768 rfl
  have hInt80 : (102066284726012797301380120141443 : Int) * 1099511627776 < ((949658873881 : Int)+1) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35004626642180622410889121759231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.lo))) = N3.frac (949658873881) 1099511627776 := root129_rdn_cert (949658873881 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47268790908650558190115618816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((949658873886 : Int)-1) * 47268790908650558190115618816000 < (40826513890572514757584790444919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28245445875972681680263938310143 rfl
  have hInt84 : (40826513890572514757584790444919 : Int) * 1099511627776 ≤ (949658873886 : Int) * 47268790908650558190115618816000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19023345032677876509851680505856 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.hi))) = N3.frac (949658873886) 1099511627776 := root129_rup_cert (949658873886 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082F00.g.lo = N3.frac (949658873881) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (949658873881 : Int) * 1099511627776 = (949658873881 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.lo))) = q11EdgeS004G003082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082F00.g.hi = N3.frac (474829436943) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (949658873886 : Int) * 549755813888 = (474829436943 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F00AtanValue.hi))) = q11EdgeS004G003082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082F00.l.lo = N3.frac (564082905615) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (564082905615 : Int) * 549755813888 = (564082905615 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.lo) = q11EdgeS004G003082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082F00.l.hi = N3.frac (1128165811231) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1128165811231 : Int) * 1099511627776 = (1128165811231 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F00LogValue.hi) = q11EdgeS004G003082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082F00.a.lo = N3.frac (747904981085) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (747904981085 : Int) * 549755813888 = (747904981085 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082F00AtanValue.lo = q11EdgeS004G003082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082F00.a.hi = N3.frac (373952490543) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (373952490543 : Int) * 274877906944 = (373952490543 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G003082F00AtanValue.hi = q11EdgeS004G003082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082F00_exact : edge (q11EdgeS004G003082X + frequencyEdge 0) q11EdgeS004G003082Y = q11EdgeS004G003082F00 := by
  rw [q11EdgeS004G003082F00U_exact]
  exact q11EdgeS004G003082F00AtU_exact

end Li2Lean.P0.Q11Data
end
