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
def q11EdgeS004G003082E2U : Rat := ((49126824210836429209 : Rat) / 214953574453150205000)
def q11EdgeS004G003082E2LogArgument : Rat := ((18097052814995422353630004313601668365681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082E2AtanArgument : Rat := ((49126824210836429209 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082E2U_exact : q11EdgeS004G003082X - 2 = q11EdgeS004G003082E2U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 1 - (2 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (49126824210836429209 : Int) * 214953574453150205000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082X - (2 : Rat)) = N3.frac (49126824210836429209) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082E2U = N3.frac (49126824210836429209) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49126824210836429209 : Int) * 214953574453150205000 = (49126824210836429209 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X - (2 : Rat)) = q11EdgeS004G003082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082E2LogArgument_exact : q11EdgeS004G003082E2U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082E2LogArgument := by
  have hBridge1 : q11EdgeS004G003082E2U = N3.frac (49126824210836429209) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49126824210836429209 : Int) * (49126824210836429209 : Int) * (46205039170185988452510448291542025000000 : Int) = (2413444857042424345530004313601668365681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082E2U * q11EdgeS004G003082E2U) = N3.frac (2413444857042424345530004313601668365681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2U ^ 2) = (q11EdgeS004G003082E2U * q11EdgeS004G003082E2U) := pow_two q11EdgeS004G003082E2U
  have hBridge8 : (q11EdgeS004G003082E2U ^ 2) = N3.frac (2413444857042424345530004313601668365681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2413444857042424345530004313601668365681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (18097052814995422353630004313601668365681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082E2U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (18097052814995422353630004313601668365681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082E2LogArgument = N3.frac (18097052814995422353630004313601668365681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18097052814995422353630004313601668365681 : Int) * 46205039170185988452510448291542025000000 = (18097052814995422353630004313601668365681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082E2U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082E2AtanArgument_exact : q11EdgeS004G003082E2U / q11EdgeS004G003082Y = q11EdgeS004G003082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G003082E2U = N3.frac (49126824210836429209) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49126824210836429209 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (49126824210836429209 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082E2U / q11EdgeS004G003082Y) = N3.frac (49126824210836429209) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082E2AtanArgument = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49126824210836429209 : Int) * 125234212410000000000 = (49126824210836429209 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082E2U / q11EdgeS004G003082Y) = q11EdgeS004G003082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082E2LogK : Int := -1
def q11EdgeS004G003082E2LogDown : Rat := ((26915246091 : Rat) / 34359738368)
def q11EdgeS004G003082E2LogUp : Rat := ((861287874913 : Rat) / 1099511627776)
def q11EdgeS004G003082E2LogY : Rat := ((-7444492277 : Rat) / 61274984459)
theorem q11EdgeS004G003082E2LogK_exact : logRed q11EdgeS004G003082E2LogArgument = q11EdgeS004G003082E2LogK := by
  have hBridge1 : q11EdgeS004G003082E2LogArgument = N3.frac (18097052814995422353630004313601668365681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17741784483221809480499977280236897024721 : Int) * 18097052814995422353630004313601668365681 + (-6948895977396028631126620228766037286141 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082E2LogArgument.num = (18097052814995422353630004313601668365681 : Int) ∧ q11EdgeS004G003082E2LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (17741784483221809480499977280236897024721) (-6948895977396028631126620228766037286141) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18097052814995422353630004313601668365681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18097052814995422353630004313601668365681 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18097052814995422353630004313601668365681 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18097052814995422353630004313601668365681 : Int) * 4 * (11551259792546497113127612072885506250000 : Int) = (18097052814995422353630004313601668365681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G003082E2LogArgument / pow2z (-2 : Int)) = N3.frac (18097052814995422353630004313601668365681) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (11551259792546497113127612072885506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11551259792546497113127612072885506249999 rfl
  have hInt42 : (4 : Int) * 11551259792546497113127612072885506250000 < (18097052814995422353630004313601668365681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8086119274800278608379564649262980097042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 135 = -2 := rfl
  have he : (Nat.log2 q11EdgeS004G003082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18097052814995422353630004313601668365681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS004G003082E2LogArgument (-2) he hBridge43
theorem q11EdgeS004G003082E2LogDown_exact : rdn (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK) = q11EdgeS004G003082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G003082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G003082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G003082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G003082E2LogArgument = N3.frac (18097052814995422353630004313601668365681) (46205039170185988452510448291542025000000) := rfl
  have hInt11 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23102519585092994226255224145771012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18097052814995422353630004313601668365681 : Int) * 2 * (23102519585092994226255224145771012500000 : Int) = (18097052814995422353630004313601668365681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK) = N3.frac (18097052814995422353630004313601668365681) (23102519585092994226255224145771012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (23102519585092994226255224145771012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (861287874912 : Int) * 23102519585092994226255224145771012500000 ≤ (18097052814995422353630004313601668365681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6254862997895425032726094123653524755456 rfl
  have hInt19 : (18097052814995422353630004313601668365681 : Int) * 1099511627776 < ((861287874912 : Int)+1) * 23102519585092994226255224145771012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16847656587197569193529130022117487744543 rfl
  have hBridge20 : (rdn (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK)) = N3.frac (861287874912) 1099511627776 := root129_rdn_cert (861287874912 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G003082E2LogDown = N3.frac (26915246091) (34359738368) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (861287874912 : Int) * 34359738368 = (26915246091 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK)) = q11EdgeS004G003082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G003082E2LogUp_exact : rup (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK) = q11EdgeS004G003082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G003082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G003082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G003082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G003082E2LogArgument = N3.frac (18097052814995422353630004313601668365681) (46205039170185988452510448291542025000000) := rfl
  have hInt18 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23102519585092994226255224145771012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18097052814995422353630004313601668365681 : Int) * 2 * (23102519585092994226255224145771012500000 : Int) = (18097052814995422353630004313601668365681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK) = N3.frac (18097052814995422353630004313601668365681) (23102519585092994226255224145771012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (23102519585092994226255224145771012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((861287874913 : Int)-1) * 23102519585092994226255224145771012500000 < (18097052814995422353630004313601668365681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254862997895425032726094123653524755455 rfl
  have hInt26 : (18097052814995422353630004313601668365681 : Int) * 1099511627776 ≤ (861287874913 : Int) * 23102519585092994226255224145771012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16847656587197569193529130022117487744544 rfl
  have hBridge27 : (rup (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK)) = N3.frac (861287874913) 1099511627776 := root129_rup_cert (861287874913 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G003082E2LogUp = N3.frac (861287874913) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (861287874913 : Int) * 1099511627776 = (861287874913 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G003082E2LogArgument / pow2z q11EdgeS004G003082E2LogK)) = q11EdgeS004G003082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G003082E2LogY_exact : logCoordinate q11EdgeS004G003082E2LogDown = q11EdgeS004G003082E2LogY := by
  have hBridge1 : q11EdgeS004G003082E2LogDown = N3.frac (26915246091) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((26915246091 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-7444492277 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082E2LogDown - (1 : Rat)) = N3.frac (-7444492277) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((26915246091 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (61274984459 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082E2LogDown + (1 : Rat)) = N3.frac (61274984459) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7444492277 : Int) * 34359738368 * (61274984459 : Int) = (-7444492277 : Int) * 34359738368 * (61274984459 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082E2LogDown - (1 : Rat)) / (q11EdgeS004G003082E2LogDown + (1 : Rat))) = N3.frac (-7444492277) (61274984459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082E2LogDown = ((q11EdgeS004G003082E2LogDown - (1 : Rat)) / (q11EdgeS004G003082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082E2LogDown = N3.frac (-7444492277) (61274984459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt23 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7444492277 : Int) * 61274984459 = (-7444492277 : Int) * 61274984459 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082E2LogDown = q11EdgeS004G003082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082E2LogH0 : Rat := ((2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868 : Rat) / 2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465)
def q11EdgeS004G003082E2LogH1 : Rat := ((231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707 : Rat) / 688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265)
def q11EdgeS004G003082E2LogH2 : Rat := ((37071491185825144670787270555775123794705968369191645730871735496288 : Rat) / 183401337100072256492731633305846794170023523621033337287229346190065)
def q11EdgeS004G003082E2LogH3 : Rat := ((1411838619394397940621830271362205113700885695 : Rat) / 9769359102544497846245710956432767207837438373)
def q11EdgeS004G003082E2LogH4 : Rat := ((41799645112318420552052 : Rat) / 371707748324618460745419)
def q11EdgeS004G003082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082E2LogP1 : Rat := ((55420465262312644729 : Rat) / 3754623720450691522681)
def q11EdgeS004G003082E2LogP2 : Rat := ((3071427969891202561329881554722571483441 : Rat) / 14097199282170992563125124035256518337427761)
def q11EdgeS004G003082E2LogP3 : Rat := ((170219967111050839234877780410347911643632085758165539432489 : Rat) / 52929678816759669983472332844400229197697986615016836157930547241)
def q11EdgeS004G003082E2LogP4 : Rat := ((9433669774229993907620314090585161473584672063900557508991314243310127337200481 : Rat) / 198731027601242348000258914908602365512391417082280621805409593612107972649889893473121)
def q11EdgeS004G003082E2LogP5 : Rat := ((522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649 : Rat) / 746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401)
def q11EdgeS004G003082E2LogP6 : Rat := ((28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121 : Rat) / 2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081)
theorem q11EdgeS004G003082E2LogH6_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 6 0 = q11EdgeS004G003082E2LogH6 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082E2LogH5_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 5 1 = q11EdgeS004G003082E2LogH5 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55420465262312644729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3754623720450691522681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH6)) = q11EdgeS004G003082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 5 0 q11EdgeS004G003082E2LogH6 q11EdgeS004G003082E2LogH5 q11EdgeS004G003082E2LogH6_exact hBridge32
theorem q11EdgeS004G003082E2LogH4_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 4 2 = q11EdgeS004G003082E2LogH4 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH4 = N3.frac (41799645112318420552052) (371707748324618460745419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41300860924957606749491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55420465262312644729 : Int) * (1 : Int) * (41300860924957606749491 : Int) = (55420465262312644729 : Int) * 3754623720450691522681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH5) = N3.frac (55420465262312644729) (41300860924957606749491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41300860924957606749491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (371707748324618460745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41300860924957606749491 + (55420465262312644729 : Int) * 9) * (371707748324618460745419 : Int) = (41799645112318420552052 : Int) * 9 * 41300860924957606749491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH5)) = N3.frac (41799645112318420552052) (371707748324618460745419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371707748324618460745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371707748324618460745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41799645112318420552052 : Int) * 371707748324618460745419 = (41799645112318420552052 : Int) * 371707748324618460745419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH5)) = q11EdgeS004G003082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 4 1 q11EdgeS004G003082E2LogH5 q11EdgeS004G003082E2LogH4 q11EdgeS004G003082E2LogH5_exact hBridge32
theorem q11EdgeS004G003082E2LogH3_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 3 3 = q11EdgeS004G003082E2LogH3 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH3 = N3.frac (1411838619394397940621830271362205113700885695) (9769359102544497846245710956432767207837438373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E2LogH4 = N3.frac (41799645112318420552052) (371707748324618460745419) := rfl
  have hInt19 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371707748324618460745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1395622728934928263749387279490395315405348339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55420465262312644729 : Int) * (41799645112318420552052 : Int) * (1395622728934928263749387279490395315405348339 : Int) = (2316555779924239553206141695972828327933908 : Int) * 3754623720450691522681 * 371707748324618460745419 := rfl
  have hBridge23 : ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH4) = N3.frac (2316555779924239553206141695972828327933908) (1395622728934928263749387279490395315405348339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1395622728934928263749387279490395315405348339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9769359102544497846245710956432767207837438373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1395622728934928263749387279490395315405348339 + (2316555779924239553206141695972828327933908 : Int) * 7) * (9769359102544497846245710956432767207837438373 : Int) = (1411838619394397940621830271362205113700885695 : Int) * 7 * 1395622728934928263749387279490395315405348339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH4)) = N3.frac (1411838619394397940621830271362205113700885695) (9769359102544497846245710956432767207837438373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9769359102544497846245710956432767207837438373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9769359102544497846245710956432767207837438373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1411838619394397940621830271362205113700885695 : Int) * 9769359102544497846245710956432767207837438373 = (1411838619394397940621830271362205113700885695 : Int) * 9769359102544497846245710956432767207837438373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH4)) = q11EdgeS004G003082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 3 2 q11EdgeS004G003082E2LogH4 q11EdgeS004G003082E2LogH3 q11EdgeS004G003082E2LogH4_exact hBridge32
theorem q11EdgeS004G003082E2LogH2_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 2 4 = q11EdgeS004G003082E2LogH2 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH2 = N3.frac (37071491185825144670787270555775123794705968369191645730871735496288) (183401337100072256492731633305846794170023523621033337287229346190065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E2LogH3 = N3.frac (1411838619394397940621830271362205113700885695) (9769359102544497846245710956432767207837438373) := rfl
  have hInt19 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9769359102544497846245710956432767207837438373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36680267420014451298546326661169358834004704724206667457445869238013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55420465262312644729 : Int) * (1411838619394397940621830271362205113700885695 : Int) * (36680267420014451298546326661169358834004704724206667457445869238013 : Int) = (78244753162138674448188778921152992140252728996995654685173251655 : Int) * 3754623720450691522681 * 9769359102544497846245710956432767207837438373 := rfl
  have hBridge23 : ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH3) = N3.frac (78244753162138674448188778921152992140252728996995654685173251655) (36680267420014451298546326661169358834004704724206667457445869238013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36680267420014451298546326661169358834004704724206667457445869238013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183401337100072256492731633305846794170023523621033337287229346190065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36680267420014451298546326661169358834004704724206667457445869238013 + (78244753162138674448188778921152992140252728996995654685173251655 : Int) * 5) * (183401337100072256492731633305846794170023523621033337287229346190065 : Int) = (37071491185825144670787270555775123794705968369191645730871735496288 : Int) * 5 * 36680267420014451298546326661169358834004704724206667457445869238013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH3)) = N3.frac (37071491185825144670787270555775123794705968369191645730871735496288) (183401337100072256492731633305846794170023523621033337287229346190065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183401337100072256492731633305846794170023523621033337287229346190065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183401337100072256492731633305846794170023523621033337287229346190065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37071491185825144670787270555775123794705968369191645730871735496288 : Int) * 183401337100072256492731633305846794170023523621033337287229346190065 = (37071491185825144670787270555775123794705968369191645730871735496288 : Int) * 183401337100072256492731633305846794170023523621033337287229346190065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH3)) = q11EdgeS004G003082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 2 3 q11EdgeS004G003082E2LogH3 q11EdgeS004G003082E2LogH2 q11EdgeS004G003082E2LogH3_exact hBridge32
theorem q11EdgeS004G003082E2LogH1_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 1 5 = q11EdgeS004G003082E2LogH1 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH1 = N3.frac (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707) (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E2LogH2 = N3.frac (37071491185825144670787270555775123794705968369191645730871735496288) (183401337100072256492731633305846794170023523621033337287229346190065) := rfl
  have hInt19 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183401337100072256492731633305846794170023523621033337287229346190065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55420465262312644729 : Int) * (37071491185825144670787270555775123794705968369191645730871735496288 : Int) * (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) = (2054519289486151823348908545025114762167811732472593692363856112078273834625452642265952 : Int) * 3754623720450691522681 * 183401337100072256492731633305846794170023523621033337287229346190065 := rfl
  have hBridge23 : ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH2) = N3.frac (2054519289486151823348908545025114762167811732472593692363856112078273834625452642265952) (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 + (2054519289486151823348908545025114762167811732472593692363856112078273834625452642265952 : Int) * 3) * (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) = (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707 : Int) * 3 * 688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH2)) = N3.frac (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707) (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707 : Int) * 688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 = (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707 : Int) * 688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH2)) = q11EdgeS004G003082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 1 4 q11EdgeS004G003082E2LogH2 q11EdgeS004G003082E2LogH1 q11EdgeS004G003082E2LogH2_exact hBridge32
theorem q11EdgeS004G003082E2LogH0_exact : hsum (q11EdgeS004G003082E2LogY ^ 2) 0 6 = q11EdgeS004G003082E2LogH0 := by
  have hBridge1 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt2 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge6 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge8 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E2LogH0 = N3.frac (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868) (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E2LogH1 = N3.frac (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707) (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265) := rfl
  have hInt19 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55420465262312644729 : Int) * (231588856168921063763647955264460846928979898462506711877611936734062982245248279603720707 : Int) * (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) = (12834762158448409253509690787334159825411691328656861837656293062882336304770291310496264028158001721831703403 : Int) * 3754623720450691522681 * 688603010638304735820897140158307196500436260190102354555744241865954125231868480884364265 := rfl
  have hBridge23 : ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH1) = N3.frac (12834762158448409253509690787334159825411691328656861837656293062882336304770291310496264028158001721831703403) (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 + (12834762158448409253509690787334159825411691328656861837656293062882336304770291310496264028158001721831703403 : Int) * 1) * (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) = (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868 : Int) * 1 * 2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH1)) = N3.frac (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868) (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868 : Int) * 2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 = (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868 : Int) * 2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082E2LogY ^ 2) * q11EdgeS004G003082E2LogH1)) = q11EdgeS004G003082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 0 5 q11EdgeS004G003082E2LogH1 q11EdgeS004G003082E2LogH0 q11EdgeS004G003082E2LogH1_exact hBridge32
theorem q11EdgeS004G003082E2LogP0_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082E2LogP0 := by
  have hBridge1 : q11EdgeS004G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082E2LogP1_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082E2LogP1 := by
  have hBridge1 : q11EdgeS004G003082E2LogP1 = N3.frac (55420465262312644729) (3754623720450691522681) := rfl
  have hBridge2 : q11EdgeS004G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt4 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge8 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge10 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55420465262312644729 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 1 * 3754623720450691522681 := rfl
  have hBridge15 : (q11EdgeS004G003082E2LogP0 * (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55420465262312644729 : Int) * 3754623720450691522681 = (55420465262312644729 : Int) * 3754623720450691522681 := rfl
  have hBridge19 : (q11EdgeS004G003082E2LogP0 * (q11EdgeS004G003082E2LogY ^ 2)) = q11EdgeS004G003082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 0 q11EdgeS004G003082E2LogP0 q11EdgeS004G003082E2LogP1 q11EdgeS004G003082E2LogP0_exact hBridge19
theorem q11EdgeS004G003082E2LogP2_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082E2LogP2 := by
  have hBridge1 : q11EdgeS004G003082E2LogP2 = N3.frac (3071427969891202561329881554722571483441) (14097199282170992563125124035256518337427761) := rfl
  have hBridge2 : q11EdgeS004G003082E2LogP1 = N3.frac (55420465262312644729) (3754623720450691522681) := rfl
  have hBridge3 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt4 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge8 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge10 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge9.trans hBridge8
  have hInt11 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14097199282170992563125124035256518337427761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55420465262312644729 : Int) * (55420465262312644729 : Int) * (14097199282170992563125124035256518337427761 : Int) = (3071427969891202561329881554722571483441 : Int) * 3754623720450691522681 * 3754623720450691522681 := rfl
  have hBridge15 : (q11EdgeS004G003082E2LogP1 * (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (3071427969891202561329881554722571483441) (14097199282170992563125124035256518337427761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14097199282170992563125124035256518337427761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14097199282170992563125124035256518337427761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3071427969891202561329881554722571483441 : Int) * 14097199282170992563125124035256518337427761 = (3071427969891202561329881554722571483441 : Int) * 14097199282170992563125124035256518337427761 := rfl
  have hBridge19 : (q11EdgeS004G003082E2LogP1 * (q11EdgeS004G003082E2LogY ^ 2)) = q11EdgeS004G003082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 1 q11EdgeS004G003082E2LogP1 q11EdgeS004G003082E2LogP2 q11EdgeS004G003082E2LogP1_exact hBridge19
theorem q11EdgeS004G003082E2LogP3_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082E2LogP3 := by
  have hBridge1 : q11EdgeS004G003082E2LogP3 = N3.frac (170219967111050839234877780410347911643632085758165539432489) (52929678816759669983472332844400229197697986615016836157930547241) := rfl
  have hBridge2 : q11EdgeS004G003082E2LogP2 = N3.frac (3071427969891202561329881554722571483441) (14097199282170992563125124035256518337427761) := rfl
  have hBridge3 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt4 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge8 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge10 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge9.trans hBridge8
  have hInt11 : (14097199282170992563125124035256518337427761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52929678816759669983472332844400229197697986615016836157930547241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3071427969891202561329881554722571483441 : Int) * (55420465262312644729 : Int) * (52929678816759669983472332844400229197697986615016836157930547241 : Int) = (170219967111050839234877780410347911643632085758165539432489 : Int) * 14097199282170992563125124035256518337427761 * 3754623720450691522681 := rfl
  have hBridge15 : (q11EdgeS004G003082E2LogP2 * (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (170219967111050839234877780410347911643632085758165539432489) (52929678816759669983472332844400229197697986615016836157930547241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52929678816759669983472332844400229197697986615016836157930547241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52929678816759669983472332844400229197697986615016836157930547241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170219967111050839234877780410347911643632085758165539432489 : Int) * 52929678816759669983472332844400229197697986615016836157930547241 = (170219967111050839234877780410347911643632085758165539432489 : Int) * 52929678816759669983472332844400229197697986615016836157930547241 := rfl
  have hBridge19 : (q11EdgeS004G003082E2LogP2 * (q11EdgeS004G003082E2LogY ^ 2)) = q11EdgeS004G003082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 2 q11EdgeS004G003082E2LogP2 q11EdgeS004G003082E2LogP3 q11EdgeS004G003082E2LogP2_exact hBridge19
theorem q11EdgeS004G003082E2LogP4_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082E2LogP4 := by
  have hBridge1 : q11EdgeS004G003082E2LogP4 = N3.frac (9433669774229993907620314090585161473584672063900557508991314243310127337200481) (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121) := rfl
  have hBridge2 : q11EdgeS004G003082E2LogP3 = N3.frac (170219967111050839234877780410347911643632085758165539432489) (52929678816759669983472332844400229197697986615016836157930547241) := rfl
  have hBridge3 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt4 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge8 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge10 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge9.trans hBridge8
  have hInt11 : (52929678816759669983472332844400229197697986615016836157930547241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170219967111050839234877780410347911643632085758165539432489 : Int) * (55420465262312644729 : Int) * (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 : Int) = (9433669774229993907620314090585161473584672063900557508991314243310127337200481 : Int) * 52929678816759669983472332844400229197697986615016836157930547241 * 3754623720450691522681 := rfl
  have hBridge15 : (q11EdgeS004G003082E2LogP3 * (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (9433669774229993907620314090585161473584672063900557508991314243310127337200481) (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9433669774229993907620314090585161473584672063900557508991314243310127337200481 : Int) * 198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 = (9433669774229993907620314090585161473584672063900557508991314243310127337200481 : Int) * 198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 := rfl
  have hBridge19 : (q11EdgeS004G003082E2LogP3 * (q11EdgeS004G003082E2LogY ^ 2)) = q11EdgeS004G003082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 3 q11EdgeS004G003082E2LogP3 q11EdgeS004G003082E2LogP4 q11EdgeS004G003082E2LogP3_exact hBridge19
theorem q11EdgeS004G003082E2LogP5_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082E2LogP5 := by
  have hBridge1 : q11EdgeS004G003082E2LogP5 = N3.frac (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649) (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401) := rfl
  have hBridge2 : q11EdgeS004G003082E2LogP4 = N3.frac (9433669774229993907620314090585161473584672063900557508991314243310127337200481) (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121) := rfl
  have hBridge3 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt4 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge8 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge10 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge9.trans hBridge8
  have hInt11 : (198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9433669774229993907620314090585161473584672063900557508991314243310127337200481 : Int) * (55420465262312644729 : Int) * (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 : Int) = (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649 : Int) * 198731027601242348000258914908602365512391417082280621805409593612107972649889893473121 * 3754623720450691522681 := rfl
  have hBridge15 : (q11EdgeS004G003082E2LogP4 * (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649) (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649 : Int) * 746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 = (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649 : Int) * 746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 := rfl
  have hBridge19 : (q11EdgeS004G003082E2LogP4 * (q11EdgeS004G003082E2LogY ^ 2)) = q11EdgeS004G003082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 4 q11EdgeS004G003082E2LogP4 q11EdgeS004G003082E2LogP5 q11EdgeS004G003082E2LogP4_exact hBridge19
theorem q11EdgeS004G003082E2LogP6_exact : (q11EdgeS004G003082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082E2LogP6 := by
  have hBridge1 : q11EdgeS004G003082E2LogP6 = N3.frac (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121) (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081) := rfl
  have hBridge2 : q11EdgeS004G003082E2LogP5 = N3.frac (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649) (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401) := rfl
  have hBridge3 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hInt4 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge8 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge10 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge9.trans hBridge8
  have hInt11 : (746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (522818368018842147285782881771723666833205927993392812105458444166442232489069352414485558000914649 : Int) * (55420465262312644729 : Int) * (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 : Int) = (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121 : Int) * 746160230221165610703830440764836459343337580559882222865428492197200614340314202494212067626513787035357401 * 3754623720450691522681 := rfl
  have hBridge15 : (q11EdgeS004G003082E2LogP5 * (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121) (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121 : Int) * 2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 = (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121 : Int) * 2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 := rfl
  have hBridge19 : (q11EdgeS004G003082E2LogP5 * (q11EdgeS004G003082E2LogY ^ 2)) = q11EdgeS004G003082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2LogY ^ 2) 5 q11EdgeS004G003082E2LogP5 q11EdgeS004G003082E2LogP6 q11EdgeS004G003082E2LogP5_exact hBridge19
def q11EdgeS004G003082E2LogPositive : QI := ⟨((-257653993517 : Rat) / 274877906944), ((-257653993515 : Rat) / 274877906944)⟩
theorem q11EdgeS004G003082E2LogPositive_exact : logPos q11EdgeS004G003082E2LogArgument q11EdgeS004G003082E2LogK = q11EdgeS004G003082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082E2LogArgument q11EdgeS004G003082E2LogK q11EdgeS004G003082E2LogDown q11EdgeS004G003082E2LogUp q11EdgeS004G003082E2LogY q11EdgeS004G003082E2LogH0 q11EdgeS004G003082E2LogP6 q11EdgeS004G003082E2LogPositive
    q11EdgeS004G003082E2LogDown_exact q11EdgeS004G003082E2LogUp_exact q11EdgeS004G003082E2LogY_exact q11EdgeS004G003082E2LogH0_exact q11EdgeS004G003082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E2LogDown = N3.frac (26915246091) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G003082E2LogUp = N3.frac (861287874913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082E2LogY = N3.frac (-7444492277) (61274984459) := rfl
  have hBridge7 : q11EdgeS004G003082E2LogH0 = N3.frac (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868) (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465) := rfl
  have hBridge8 : q11EdgeS004G003082E2LogP6 = N3.frac (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121) (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (26915246091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26915246090 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (61274984459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61274984458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7444492277 : Int) * 1 < (0 : Int) * 61274984459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7444492276 rfl
  have hBridge16 : q11EdgeS004G003082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082E2LogY) = N3.frac (7444492277) (61274984459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7444492277) (61274984459))
  have hInt18 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7444492277 : Int) * (2598279959874787250342282168037492491450076407968648764066366018526182464993959002952941078354028273799345097868 : Int) * (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) = (-19342875094771723572191185206509929099045582350182506982217656940373404282940350649137790052242615356138866028736135165436 : Int) * 61274984459 * 2585445197716338841088772477250158331624664716639991902228709725463300128689188711642444814325870272077513394465 := rfl
  have hBridge22 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0) = N3.frac (-19342875094771723572191185206509929099045582350182506982217656940373404282940350649137790052242615356138866028736135165436) (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19342875094771723572191185206509929099045582350182506982217656940373404282940350649137790052242615356138866028736135165436 : Int) * (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) = (-38685750189543447144382370413019858198091164700365013964435313880746808565880701298275580104485230712277732057472270330872 : Int) * 1 * 158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) = N3.frac (-38685750189543447144382370413019858198091164700365013964435313880746808565880701298275580104485230712277732057472270330872) (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171664987836865514017325713439961188123190463757121917591062635006797957817038028014457541395534616988184678186665486216064237528395196549179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7444492277 : Int) * (28974837203287229392098690955736006166217310266130253664369740595042137266487374802866532775938208802087032780188735121 : Int) * (171664987836865514017325713439961188123190463757121917591062635006797957817038028014457541395534616988184678186665486216064237528395196549179 : Int) = (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * 61274984459 * 2801550899645337338319270310236492525638854422040938237932008008292687306302594129140316644066839370557900220758756703841732712081 := rfl
  have hBridge32 : ((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) = N3.frac (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517) (171664987836865514017325713439961188123190463757121917591062635006797957817038028014457541395534616988184678186665486216064237528395196549179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (61274984459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7444492277 : Int) * (-7444492277 : Int) * (3754623720450691522681 : Int) = (55420465262312644729 : Int) * 61274984459 * 61274984459 := rfl
  have hBridge37 : (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) = N3.frac (55420465262312644729) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082E2LogY ^ 2) = (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogY) := pow_two q11EdgeS004G003082E2LogY
  have hBridge39 : (q11EdgeS004G003082E2LogY ^ 2) = N3.frac (55420465262312644729) (3754623720450691522681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3754623720450691522681 - (55420465262312644729 : Int) * 1) * (3754623720450691522681 : Int) = (3699203255188378877952 : Int) * 1 * 3754623720450691522681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2)) = N3.frac (3699203255188378877952) (3754623720450691522681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (171664987836865514017325713439961188123190463757121917591062635006797957817038028014457541395534616988184678186665486216064237528395196549179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3754623720450691522681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (169131111154803128507216742456926998748439758200426709977026416140365120963762347796955900673826135370660249967256977520698555503786661511168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3699203255188378877952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * 3754623720450691522681 * (169131111154803128507216742456926998748439758200426709977026416140365120963762347796955900673826135370660249967256977520698555503786661511168 : Int) = (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * 171664987836865514017325713439961188123190463757121917591062635006797957817038028014457541395534616988184678186665486216064237528395196549179 * (3699203255188378877952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))) = N3.frac (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517) (169131111154803128507216742456926998748439758200426709977026416140365120963762347796955900673826135370660249967256977520698555503786661511168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (169131111154803128507216742456926998748439758200426709977026416140365120963762347796955900673826135370660249967256977520698555503786661511168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * (84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 : Int) = (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * 1 * 169131111154803128507216742456926998748439758200426709977026416140365120963762347796955900673826135370660249967256977520698555503786661511168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2)))) = N3.frac (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517) (84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G003082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G003082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G003082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G003082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((861287874913 : Int) * 34359738368 - (26915246091 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS004G003082E2LogUp - q11EdgeS004G003082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (861287874912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (26915246091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (861287874912 : Int) = (1 : Int) * 1099511627776 * (26915246091 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082E2LogUp - q11EdgeS004G003082E2LogDown) / q11EdgeS004G003082E2LogDown) = N3.frac (1) (861287874912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3617526544144400248626580324773160806563850383731349074508620567446698420613805772323778986634614562094677568744107574748274659386548037877760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38685750189543447144382370413019858198091164700365013964435313880746808565880701298275580104485230712277732057472270330872 : Int) * 84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 - (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * 158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435) * (3617526544144400248626580324773160806563850383731349074508620567446698420613805772323778986634614562094677568744107574748274659386548037877760 : Int) = (-883373166864557940183596355655256862001787500133306539949123463039876176071348881635944314312135697572743187576966087845001882282183465729117 : Int) * 158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 * 84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) = N3.frac (-883373166864557940183596355655256862001787500133306539949123463039876176071348881635944314312135697572743187576966087845001882282183465729117) (3617526544144400248626580324773160806563850383731349074508620567446698420613805772323778986634614562094677568744107574748274659386548037877760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3617526544144400248626580324773160806563850383731349074508620567446698420613805772323778986634614562094677568744107574748274659386548037877760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (344994215406837487089784653165165024429688490269789607478010231728238908826237275345209025062047439774959332346354253268077341021208576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-883373166864557940183596355655256862001787500133306539949123463039876176071348881635944314312135697572743187576966087845001882282183465729117 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 3617526544144400248626580324773160806563850383731349074508620567446698420613805772323778986634614562094677568744107574748274659386548037877760) * (344994215406837487089784653165165024429688490269789607478010231728238908826237275345209025062047439774959332346354253268077341021208576000000000000000000000 : Int) = (-323376797822858000316541081819963842797506746487796275809506605717454191835170984949400248385197578165604550823447532686211676970303534100577233109777746893 : Int) * 3617526544144400248626580324773160806563850383731349074508620567446698420613805772323778986634614562094677568744107574748274659386548037877760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogK : Rat) * L2.hi)) = N3.frac (-323376797822858000316541081819963842797506746487796275809506605717454191835170984949400248385197578165604550823447532686211676970303534100577233109777746893) (344994215406837487089784653165165024429688490269789607478010231728238908826237275345209025062047439774959332346354253268077341021208576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38685750189543447144382370413019858198091164700365013964435313880746808565880701298275580104485230712277732057472270330872 : Int) * 84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 + (215702951787204058222206109641786446755229144579919488080451483932284575369939152637944300712239366856350337013960877210683160517 : Int) * 158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435) * (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 : Int) = (-7950358501614930188776220076066213053591911937198232418215573161536937942014280811688645681278004166606264375713305031104267065087425157963963 : Int) * 158423114309664844778092604182890382825590698733201142506950035891385871960282738347209038362582841483199734889207211619435 * 84565555577401564253608371228463499374219879100213354988513208070182560481881173898477950336913067685330124983628488760349277751893330755584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) = N3.frac (-7950358501614930188776220076066213053591911937198232418215573161536937942014280811688645681278004166606264375713305031104267065087425157963963) (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (861287874912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7950358501614930188776220076066213053591911937198232418215573161536937942014280811688645681278004166606264375713305031104267065087425157963963 : Int) * 861287874912 + (1 : Int) * 32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840) * (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 : Int) = (-7950358501577128961282304513563833936246079326254408411385523853955983172188751449011653582827193727014992003809910864727321778572268240019643 : Int) * 32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 * 861287874912 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogUp - q11EdgeS004G003082E2LogDown) / q11EdgeS004G003082E2LogDown)) = N3.frac (-7950358501577128961282304513563833936246079326254408411385523853955983172188751449011653582827193727014992003809910864727321778572268240019643) (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3104947938661537383808061878486485219867196412428106467302092085554150179436135478106881225558426957974633991117188279412696069190877184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7950358501577128961282304513563833936246079326254408411385523853955983172188751449011653582827193727014992003809910864727321778572268240019643 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840) * (3104947938661537383808061878486485219867196412428106467302092085554150179436135478106881225558426957974633991117188279412696069190877184000000000000000000000 : Int) = (-2910391180386277298754686727591491618563061874446731872355934706387919201381120347353777199249322167581683681327797255146159298428257937608630569338242438603 : Int) * 32557738897299602237639222922958447259074653453582141670577585107020285785524251950914010879711531058852098118696968172734471934478932340899840 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogUp - q11EdgeS004G003082E2LogDown) / q11EdgeS004G003082E2LogDown)) + ((q11EdgeS004G003082E2LogK : Rat) * L2.lo)) = N3.frac (-2910391180386277298754686727591491618563061874446731872355934706387919201381120347353777199249322167581683681327797255146159298428257937608630569338242438603) (3104947938661537383808061878486485219867196412428106467302092085554150179436135478106881225558426957974633991117188279412696069190877184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (344994215406837487089784653165165024429688490269789607478010231728238908826237275345209025062047439774959332346354253268077341021208576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1030615974068 : Int) * 344994215406837487089784653165165024429688490269789607478010231728238908826237275345209025062047439774959332346354253268077341021208576000000000000000000000 ≤ (-323376797822858000316541081819963842797506746487796275809506605717454191835170984949400248385197578165604550823447532686211676970303534100577233109777746893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142176835871376764329645570817603192068902289991631715246655282766553736192656224439341649858423250222710828526734369615159609104009490262067012095843500032 rfl
  have hInt115 : (-323376797822858000316541081819963842797506746487796275809506605717454191835170984949400248385197578165604550823447532686211676970303534100577233109777746893 : Int) * 1099511627776 < ((-1030615974068 : Int)+1) * 344994215406837487089784653165165024429688490269789607478010231728238908826237275345209025062047439774959332346354253268077341021208576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202817379535460722760139082347561832360786200278157892231354948961685172633581050905867375203624189552248503819619883652917731917199085737932987904156499967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogK : Rat) * L2.hi))) = N3.frac (-1030615974068) 1099511627776 := root129_rdn_cert (-1030615974068 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3104947938661537383808061878486485219867196412428106467302092085554150179436135478106881225558426957974633991117188279412696069190877184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1030615974060 : Int)-1) * 3104947938661537383808061878486485219867196412428106467302092085554150179436135478106881225558426957974633991117188279412696069190877184000000000000000000000 < (-2910391180386277298754686727591491618563061874446731872355934706387919201381120347353777199249322167581683681327797255146159298428257937608630569338242438603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924634202429440797846743803577319976265732554865256421955767728529117037177232057075146217570840585738603144189989349849697787122678104675421204691730563071 rfl
  have hInt119 : (-2910391180386277298754686727591491618563061874446731872355934706387919201381120347353777199249322167581683681327797255146159298428257937608630569338242438603 : Int) * 1099511627776 ≤ (-1030615974060 : Int) * 3104947938661537383808061878486485219867196412428106467302092085554150179436135478106881225558426957974633991117188279412696069190877184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2180313736232096585961318074909165243601463857562850045346324357025033142258903421031735007987586372236030846927198929562998282068199079324578795308269436928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogUp - q11EdgeS004G003082E2LogDown) / q11EdgeS004G003082E2LogDown)) + ((q11EdgeS004G003082E2LogK : Rat) * L2.lo))) = N3.frac (-1030615974060) 1099511627776 := root129_rup_cert (-1030615974060 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082E2LogPositive.lo = N3.frac (-257653993517) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G003082E2LogPositive.hi = N3.frac (-257653993515) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1030615974068 : Int) * 274877906944 = (-257653993517 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogK : Rat) * L2.hi))) = q11EdgeS004G003082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1030615974060 : Int) * 274877906944 = (-257653993515 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082E2LogY * q11EdgeS004G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082E2LogY) * q11EdgeS004G003082E2LogP6) / ((1 : Rat) - (q11EdgeS004G003082E2LogY ^ 2))))) + ((q11EdgeS004G003082E2LogUp - q11EdgeS004G003082E2LogDown) / q11EdgeS004G003082E2LogDown)) + ((q11EdgeS004G003082E2LogK : Rat) * L2.lo))) = q11EdgeS004G003082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082E2LogValue : QI := ⟨((-257653993517 : Rat) / 274877906944), ((-257653993515 : Rat) / 274877906944)⟩
theorem q11EdgeS004G003082E2LogValue_exact : logI q11EdgeS004G003082E2LogArgument = q11EdgeS004G003082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082E2LogArgument q11EdgeS004G003082E2LogK q11EdgeS004G003082E2LogPositive q11EdgeS004G003082E2LogValue q11EdgeS004G003082E2LogK_exact q11EdgeS004G003082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E2LogArgument = N3.frac (18097052814995422353630004313601668365681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (18097052814995422353630004313601668365681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18097052814995422353630004313601668365680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082E2LogPositive.lo = N3.frac (-257653993517) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G003082E2LogPositive.hi = N3.frac (-257653993515) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G003082E2LogValue.lo = N3.frac (-257653993517) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G003082E2LogValue.hi = N3.frac (-257653993515) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-257653993517 : Int) * 274877906944 = (-257653993517 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G003082E2LogPositive.lo = q11EdgeS004G003082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-257653993515 : Int) * 274877906944 = (-257653993515 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G003082E2LogPositive.hi = q11EdgeS004G003082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082E2AtanMagnitude : Rat := ((49126824210836429209 : Rat) / 125234212410000000000)
def q11EdgeS004G003082E2AtanReduced : Rat := ((49126824210836429209 : Rat) / 125234212410000000000)
def q11EdgeS004G003082E2AtanRatio : Rat := ((-26980563988327141582 : Rat) / 299595249030836429209)
def q11EdgeS004G003082E2AtanDown : Rat := ((-12377300677 : Rat) / 137438953472)
def q11EdgeS004G003082E2AtanUp : Rat := ((-99018405415 : Rat) / 1099511627776)
def q11EdgeS004G003082E2AtanIndex : Nat := 2
theorem q11EdgeS004G003082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082E2AtanArgument = q11EdgeS004G003082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082E2AtanArgument = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (49126824210836429209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49126824210836429209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082E2AtanMagnitude = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49126824210836429209 : Int) * 125234212410000000000 = (49126824210836429209 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082E2AtanArgument = q11EdgeS004G003082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082E2AtanMagnitude = q11EdgeS004G003082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G003082E2AtanMagnitude = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (49126824210836429209 : Int) * 1 ≤ (1 : Int) * 125234212410000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76107388199163570791 rfl
  have hBridge6 : q11EdgeS004G003082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082E2AtanReduced = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49126824210836429209 : Int) * 125234212410000000000 = (49126824210836429209 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082E2AtanMagnitude = q11EdgeS004G003082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082E2AtanIndex_exact : atIdx q11EdgeS004G003082E2AtanReduced = q11EdgeS004G003082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G003082E2AtanReduced = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt12 : (1 : Int) * 125234212410000000000 ≤ (49126824210836429209 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267780381276691433672 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt24 : (3 : Int) * 125234212410000000000 ≤ (49126824210836429209 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17311956456691433672 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (49126824210836429209 : Int) * 8 < (5 : Int) * 125234212410000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233156468363308566327 rfl
  have hBridge37 : q11EdgeS004G003082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G003082E2AtanIndex]
theorem q11EdgeS004G003082E2AtanRatio_exact : (q11EdgeS004G003082E2AtanReduced - (q11EdgeS004G003082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082E2AtanReduced * ((q11EdgeS004G003082E2AtanIndex : Rat) / 4)) = q11EdgeS004G003082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G003082E2AtanReduced = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G003082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G003082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49126824210836429209 : Int) * 2 - (1 : Int) * 125234212410000000000) * (125234212410000000000 : Int) = (-13490281994163570791 : Int) * 125234212410000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G003082E2AtanReduced - ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13490281994163570791) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250468424820000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49126824210836429209 : Int) * (1 : Int) * (250468424820000000000 : Int) = (49126824210836429209 : Int) * 125234212410000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G003082E2AtanReduced * ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (49126824210836429209) (250468424820000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250468424820000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250468424820000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 250468424820000000000 + (49126824210836429209 : Int) * 1) * (250468424820000000000 : Int) = (299595249030836429209 : Int) * 1 * 250468424820000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082E2AtanReduced * ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (299595249030836429209) (250468424820000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (250468424820000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299595249030836429209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299595249030836429209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-13490281994163570791 : Int) * 250468424820000000000 * (299595249030836429209 : Int) = (-26980563988327141582 : Int) * 125234212410000000000 * (299595249030836429209 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082E2AtanReduced - ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082E2AtanReduced * ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26980563988327141582) (299595249030836429209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082E2AtanRatio = N3.frac (-26980563988327141582) (299595249030836429209) := rfl
  have hInt35 : (299595249030836429209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (299595249030836429209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-26980563988327141582 : Int) * 299595249030836429209 = (-26980563988327141582 : Int) * 299595249030836429209 := rfl
  have hBridge38 : ((q11EdgeS004G003082E2AtanReduced - ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082E2AtanReduced * ((q11EdgeS004G003082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082E2AtanDown_exact : rdn q11EdgeS004G003082E2AtanRatio = q11EdgeS004G003082E2AtanDown := by
  have hBridge1 : q11EdgeS004G003082E2AtanRatio = N3.frac (-26980563988327141582) (299595249030836429209) := rfl
  have hInt2 : 0 < (299595249030836429209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99018405416 : Int) * 299595249030836429209 ≤ (-26980563988327141582 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122740528972510414312 rfl
  have hInt4 : (-26980563988327141582 : Int) * 1099511627776 < ((-99018405416 : Int)+1) * 299595249030836429209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176854720058326014896 rfl
  have hBridge5 : (rdn q11EdgeS004G003082E2AtanRatio) = N3.frac (-99018405416) 1099511627776 := root129_rdn_cert (-99018405416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99018405416 : Int) * 137438953472 = (-12377300677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082E2AtanRatio) = q11EdgeS004G003082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082E2AtanUp_exact : rup q11EdgeS004G003082E2AtanRatio = q11EdgeS004G003082E2AtanUp := by
  have hBridge1 : q11EdgeS004G003082E2AtanRatio = N3.frac (-26980563988327141582) (299595249030836429209) := rfl
  have hInt2 : 0 < (299595249030836429209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99018405415 : Int)-1) * 299595249030836429209 < (-26980563988327141582 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122740528972510414311 rfl
  have hInt4 : (-26980563988327141582 : Int) * 1099511627776 ≤ (-99018405415 : Int) * 299595249030836429209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176854720058326014897 rfl
  have hBridge5 : (rup q11EdgeS004G003082E2AtanRatio) = N3.frac (-99018405415) 1099511627776 := root129_rup_cert (-99018405415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082E2AtanUp = N3.frac (-99018405415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99018405415 : Int) * 1099511627776 = (-99018405415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082E2AtanRatio) = q11EdgeS004G003082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082E2AtanH0 : Rat := ((1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331 : Rat) / (495 * 2 ^ 370))
def q11EdgeS004G003082E2AtanH1 : Rat := ((20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181 : Rat) / (495 * 2 ^ 296))
def q11EdgeS004G003082E2AtanH2 : Rat := ((663417465937571855356811106045582358601376989507970345025099964200171 : Rat) / (495 * 2 ^ 222))
def q11EdgeS004G003082E2AtanH3 : Rat := ((35103034808239477734418063674750400838512143055 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G003082E2AtanH4 : Rat := ((206405347097824607477663 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G003082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082E2AtanP1 : Rat := ((153197572048864658329 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G003082E2AtanP2 : Rat := ((23469496081667078027612509209609909072241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G003082E2AtanP3 : Rat := ((3595469816921738973349251416286945627142047849039813843345289 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G003082E2AtanP4 : Rat := ((550817246327386328870990982457955732618959973474018809025186506611139877356762081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G003082E2AtanP5 : Rat := ((84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G003082E2AtanP6 : Rat := ((12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G003082E2AtanH6_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 6 0 = q11EdgeS004G003082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082E2AtanH5_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 5 1 = q11EdgeS004G003082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-153197572048864658329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH6)) = q11EdgeS004G003082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E2AtanDown ^ 2) 5 0 q11EdgeS004G003082E2AtanH6 q11EdgeS004G003082E2AtanH5 q11EdgeS004G003082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b55510b1ed1ca77 : q11EdgeS004G003082E2AtanH4 = N3.frac (206405347097824607477663) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanH4_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 4 2 = q11EdgeS004G003082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH4 = N3.frac (206405347097824607477663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3b55510b1ed1ca77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-153197572048864658329 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-153197572048864658329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH5) = N3.frac (-153197572048864658329) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-153197572048864658329 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206405347097824607477663 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH5)) = N3.frac (206405347097824607477663) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206405347097824607477663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206405347097824607477663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH5)) = q11EdgeS004G003082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E2AtanDown ^ 2) 4 1 q11EdgeS004G003082E2AtanH5 q11EdgeS004G003082E2AtanH4 q11EdgeS004G003082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bbf9fda20cf3337 : q11EdgeS004G003082E2AtanH3 = N3.frac (35103034808239477734418063674750400838512143055) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanH3_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 3 3 = q11EdgeS004G003082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH3 = N3.frac (35103034808239477734418063674750400838512143055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1bbf9fda20cf3337
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E2AtanH4 = N3.frac (206405347097824607477663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3b55510b1ed1ca77
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-153197572048864658329 : Int) * (206405347097824607477663 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-31620798033289903110644867017800540994405127 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH4) = N3.frac (-31620798033289903110644867017800540994405127) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-31620798033289903110644867017800540994405127 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35103034808239477734418063674750400838512143055 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH4)) = N3.frac (35103034808239477734418063674750400838512143055) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35103034808239477734418063674750400838512143055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35103034808239477734418063674750400838512143055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH4)) = q11EdgeS004G003082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E2AtanDown ^ 2) 3 2 q11EdgeS004G003082E2AtanH4 q11EdgeS004G003082E2AtanH3 q11EdgeS004G003082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b48c9f257a28b710 : q11EdgeS004G003082E2AtanH2 = N3.frac (663417465937571855356811106045582358601376989507970345025099964200171) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanH2_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 2 4 = q11EdgeS004G003082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH2 = N3.frac (663417465937571855356811106045582358601376989507970345025099964200171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b48c9f257a28b710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E2AtanH3 = N3.frac (35103034808239477734418063674750400838512143055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1bbf9fda20cf3337
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-153197572048864658329 : Int) * (35103034808239477734418063674750400838512143055 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-768242814881295912239503471630700114228466989981764776442877893585 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH3) = N3.frac (-768242814881295912239503471630700114228466989981764776442877893585) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-768242814881295912239503471630700114228466989981764776442877893585 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (663417465937571855356811106045582358601376989507970345025099964200171 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH3)) = N3.frac (663417465937571855356811106045582358601376989507970345025099964200171) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (663417465937571855356811106045582358601376989507970345025099964200171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (663417465937571855356811106045582358601376989507970345025099964200171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH3)) = q11EdgeS004G003082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E2AtanDown ^ 2) 2 3 q11EdgeS004G003082E2AtanH3 q11EdgeS004G003082E2AtanH2 q11EdgeS004G003082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11b7768a76f4d244 : q11EdgeS004G003082E2AtanH1 = N3.frac (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanH1_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 1 5 = q11EdgeS004G003082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH1 = N3.frac (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_11b7768a76f4d244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E2AtanH2 = N3.frac (663417465937571855356811106045582358601376989507970345025099964200171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b48c9f257a28b710
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-153197572048864658329 : Int) * (663417465937571855356811106045582358601376989507970345025099964200171 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-101633945036446379618729099464714921743674238902176772407077182304668873864523487678374259 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH2) = N3.frac (-101633945036446379618729099464714921743674238902176772407077182304668873864523487678374259) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-101633945036446379618729099464714921743674238902176772407077182304668873864523487678374259 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH2)) = N3.frac (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH2)) = q11EdgeS004G003082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E2AtanDown ^ 2) 1 4 q11EdgeS004G003082E2AtanH2 q11EdgeS004G003082E2AtanH1 q11EdgeS004G003082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f182b51286b594cb : q11EdgeS004G003082E2AtanH0 = N3.frac (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanH0_exact : hsum (-q11EdgeS004G003082E2AtanDown ^ 2) 0 6 = q11EdgeS004G003082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge8 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (-153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E2AtanH0 = N3.frac (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f182b51286b594cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E2AtanH1 = N3.frac (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_11b7768a76f4d244
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-153197572048864658329 : Int) * (20905299560912941385024617062256997364099593570777790812278121201662388279944886294837911181 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-3202641135686059043873493098261176786191709599016147954528737783639806018850096384294884998228861818295613876549 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH1) = N3.frac (-3202641135686059043873493098261176786191709599016147954528737783639806018850096384294884998228861818295613876549) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-3202641135686059043873493098261176786191709599016147954528737783639806018850096384294884998228861818295613876549 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH1)) = N3.frac (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082E2AtanDown ^ 2)) * q11EdgeS004G003082E2AtanH1)) = q11EdgeS004G003082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E2AtanDown ^ 2) 0 5 q11EdgeS004G003082E2AtanH1 q11EdgeS004G003082E2AtanH0 q11EdgeS004G003082E2AtanH1_exact hBridge33
theorem q11EdgeS004G003082E2AtanP0_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89f7037a44c04c00 : q11EdgeS004G003082E2AtanP1 = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanP1_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP1 = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_89f7037a44c04c00
  have hBridge2 : q11EdgeS004G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge10 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (153197572048864658329 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E2AtanP0 * (q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153197572048864658329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (153197572048864658329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E2AtanP0 * (q11EdgeS004G003082E2AtanDown ^ 2)) = q11EdgeS004G003082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2AtanDown ^ 2) 0 q11EdgeS004G003082E2AtanP0 q11EdgeS004G003082E2AtanP1 q11EdgeS004G003082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_45ca662db99d3997 : q11EdgeS004G003082E2AtanP2 = N3.frac (23469496081667078027612509209609909072241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanP2_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP2 = N3.frac (23469496081667078027612509209609909072241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_45ca662db99d3997
  have hBridge2 : q11EdgeS004G003082E2AtanP1 = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_89f7037a44c04c00
  have hBridge3 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge10 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153197572048864658329 : Int) * (153197572048864658329 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (23469496081667078027612509209609909072241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E2AtanP1 * (q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (23469496081667078027612509209609909072241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23469496081667078027612509209609909072241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (23469496081667078027612509209609909072241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E2AtanP1 * (q11EdgeS004G003082E2AtanDown ^ 2)) = q11EdgeS004G003082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2AtanDown ^ 2) 1 q11EdgeS004G003082E2AtanP1 q11EdgeS004G003082E2AtanP2 q11EdgeS004G003082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_248afaf2271822f1 : q11EdgeS004G003082E2AtanP3 = N3.frac (3595469816921738973349251416286945627142047849039813843345289) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanP3_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP3 = N3.frac (3595469816921738973349251416286945627142047849039813843345289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_248afaf2271822f1
  have hBridge2 : q11EdgeS004G003082E2AtanP2 = N3.frac (23469496081667078027612509209609909072241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_45ca662db99d3997
  have hBridge3 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge10 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23469496081667078027612509209609909072241 : Int) * (153197572048864658329 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3595469816921738973349251416286945627142047849039813843345289 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E2AtanP2 * (q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (3595469816921738973349251416286945627142047849039813843345289) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3595469816921738973349251416286945627142047849039813843345289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3595469816921738973349251416286945627142047849039813843345289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E2AtanP2 * (q11EdgeS004G003082E2AtanDown ^ 2)) = q11EdgeS004G003082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2AtanDown ^ 2) 2 q11EdgeS004G003082E2AtanP2 q11EdgeS004G003082E2AtanP3 q11EdgeS004G003082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4247bce19b2d840e : q11EdgeS004G003082E2AtanP4 = N3.frac (550817246327386328870990982457955732618959973474018809025186506611139877356762081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanP4_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP4 = N3.frac (550817246327386328870990982457955732618959973474018809025186506611139877356762081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4247bce19b2d840e
  have hBridge2 : q11EdgeS004G003082E2AtanP3 = N3.frac (3595469816921738973349251416286945627142047849039813843345289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_248afaf2271822f1
  have hBridge3 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge10 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3595469816921738973349251416286945627142047849039813843345289 : Int) * (153197572048864658329 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (550817246327386328870990982457955732618959973474018809025186506611139877356762081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E2AtanP3 * (q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (550817246327386328870990982457955732618959973474018809025186506611139877356762081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (550817246327386328870990982457955732618959973474018809025186506611139877356762081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (550817246327386328870990982457955732618959973474018809025186506611139877356762081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E2AtanP3 * (q11EdgeS004G003082E2AtanDown ^ 2)) = q11EdgeS004G003082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2AtanDown ^ 2) 3 q11EdgeS004G003082E2AtanP3 q11EdgeS004G003082E2AtanP4 q11EdgeS004G003082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3f81d9eb32c62e6 : q11EdgeS004G003082E2AtanP5 = N3.frac (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanP5_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP5 = N3.frac (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b3f81d9eb32c62e6
  have hBridge2 : q11EdgeS004G003082E2AtanP4 = N3.frac (550817246327386328870990982457955732618959973474018809025186506611139877356762081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4247bce19b2d840e
  have hBridge3 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge10 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (550817246327386328870990982457955732618959973474018809025186506611139877356762081 : Int) * (153197572048864658329 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E2AtanP4 * (q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E2AtanP4 * (q11EdgeS004G003082E2AtanDown ^ 2)) = q11EdgeS004G003082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2AtanDown ^ 2) 4 q11EdgeS004G003082E2AtanP4 q11EdgeS004G003082E2AtanP5 q11EdgeS004G003082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_effd4bca581c1940 : q11EdgeS004G003082E2AtanP6 = N3.frac (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanP6_exact : (q11EdgeS004G003082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G003082E2AtanP6 = N3.frac (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_effd4bca581c1940
  have hBridge2 : q11EdgeS004G003082E2AtanP5 = N3.frac (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b3f81d9eb32c62e6
  have hBridge3 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12377300677 : Int) * (-12377300677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (153197572048864658329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E2AtanDown ^ 2) = (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanDown) := pow_two q11EdgeS004G003082E2AtanDown
  have hBridge10 : (q11EdgeS004G003082E2AtanDown ^ 2) = N3.frac (153197572048864658329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84383864779996999232537682782320012998153908583636446076125091921523817564488178363132474725808022649 : Int) * (153197572048864658329 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E2AtanP5 * (q11EdgeS004G003082E2AtanDown ^ 2)) = N3.frac (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E2AtanP5 * (q11EdgeS004G003082E2AtanDown ^ 2)) = q11EdgeS004G003082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E2AtanDown ^ 2) 5 q11EdgeS004G003082E2AtanP5 q11EdgeS004G003082E2AtanP6 q11EdgeS004G003082E2AtanP5_exact hBridge19
def q11EdgeS004G003082E2AtanSeries : QI := ⟨((-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619 : Rat) / (6435 * 2 ^ 481)), ((-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS004G003082E2AtanShifted : QI := ⟨((1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Rat) / (613689422607421875 * 2 ^ 481)), ((286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS004G003082E2AtanPositive : QI := ⟨((1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Rat) / (613689422607421875 * 2 ^ 481)), ((286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS004G003082E2AtanValue : QI := ⟨((205516961761 : Rat) / 549755813888), ((102758480881 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6be85b664cd604a6 : q11EdgeS004G003082E2AtanSeries.lo = N3.frac (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27d0c99bf95dc3d9 : q11EdgeS004G003082E2AtanSeries.hi = N3.frac (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanSeries_exact : atser q11EdgeS004G003082E2AtanRatio = q11EdgeS004G003082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082E2AtanRatio q11EdgeS004G003082E2AtanDown q11EdgeS004G003082E2AtanUp q11EdgeS004G003082E2AtanH0 q11EdgeS004G003082E2AtanP6 q11EdgeS004G003082E2AtanSeries
    q11EdgeS004G003082E2AtanDown_exact q11EdgeS004G003082E2AtanUp_exact q11EdgeS004G003082E2AtanH0_exact q11EdgeS004G003082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E2AtanDown = N3.frac (-12377300677) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G003082E2AtanUp = N3.frac (-99018405415) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082E2AtanH0 = N3.frac (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f182b51286b594cb
  have hBridge7 : q11EdgeS004G003082E2AtanP6 = N3.frac (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_effd4bca581c1940
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12377300677 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12377300676 rfl
  have hBridge11 : q11EdgeS004G003082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-12377300677 : Int) * (1187226623220714527508746431802317975649994260791633028109582909866606304631242631438584863303042698374531586758331 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (-14694660887342173841757742333768164610181943479142394034756300580479576194004747657456057912482702846750996608341774521690087 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanH0) = N3.frac (-14694660887342173841757742333768164610181943479142394034756300580479576194004747657456057912482702846750996608341774521690087) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G003082E2AtanDown) = N3.frac (12377300677) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12377300677) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12377300677 : Int) * (12927403204395243170665726521900859607101072794416692120266586508515948732059521774259273201819233675588645213190478493521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) = N3.frac (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) / (13 : Rat)) = N3.frac (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-14694660887342173841757742333768164610181943479142394034756300580479576194004747657456057912482702846750996608341774521690087 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanH0) - (((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) / (13 : Rat))) = N3.frac (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-14694660887342173841757742333768164610181943479142394034756300580479576194004747657456057912482702846750996608341774521690087 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (160006356433613212671860523420220364941854062305760005200276186612333518506617610460835543374405158604484536770735318787811413413717 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-3608465850678971265644202711339254611603401598916275982644281098492039647521416312643877701309860865809300029299047190646745019167513843952751450789 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanH0) + (((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) / (13 : Rat))) = N3.frac (-3608465850678971265644202711339254611603401598916275982644281098492039647521416312643877701309860865809300029299047190646745019167513843952751450789) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-99018405415 : Int) * 137438953472 - (-12377300677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G003082E2AtanUp - q11EdgeS004G003082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-3608465850678971265644202711339254611603401598916275982644281098492039647521416312643877701309860865809300029299047190646745019167513843952751450789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanH0) + (((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G003082E2AtanUp - q11EdgeS004G003082E2AtanDown)) = N3.frac (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G003082E2AtanSeries.lo = N3.frac (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6be85b664cd604a6
  have hBridge53 : q11EdgeS004G003082E2AtanSeries.hi = N3.frac (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_27d0c99bf95dc3d9
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanH0) - (((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) / (13 : Rat))) = q11EdgeS004G003082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G003082E2AtanDown * q11EdgeS004G003082E2AtanH0) + (((-q11EdgeS004G003082E2AtanDown) * q11EdgeS004G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G003082E2AtanUp - q11EdgeS004G003082E2AtanDown)) = q11EdgeS004G003082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f93395d7cc211cc1 : q11EdgeS004G003082E2AtanShifted.lo = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5848f71be4fb8024 : q11EdgeS004G003082E2AtanShifted.hi = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanShifted_exact : atanS q11EdgeS004G003082E2AtanReduced = q11EdgeS004G003082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082E2AtanReduced q11EdgeS004G003082E2AtanRatio q11EdgeS004G003082E2AtanIndex q11EdgeS004G003082E2AtanSeries q11EdgeS004G003082E2AtanShifted
    q11EdgeS004G003082E2AtanIndex_exact q11EdgeS004G003082E2AtanRatio_exact q11EdgeS004G003082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082E2AtanSeries.lo = N3.frac (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6be85b664cd604a6
  have hBridge9 : q11EdgeS004G003082E2AtanSeries.hi = N3.frac (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_27d0c99bf95dc3d9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-3608465850679129671937071988419799753521587617077568418165963800897187920946162522827199252744217092997240690406065630338148047133113777252031030619 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G003082E2AtanSeries.lo) = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-3608465850642430584465747786802653840480281995958731590800352256945856917586045892182864297898891807908182306296051043564429996862808413003687893669 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G003082E2AtanSeries.hi) = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082E2AtanShifted.lo = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f93395d7cc211cc1
  have hBridge21 : q11EdgeS004G003082E2AtanShifted.hi = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5848f71be4fb8024
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G003082E2AtanSeries.lo) = q11EdgeS004G003082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G003082E2AtanSeries.hi) = q11EdgeS004G003082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f485fd90870b726f : q11EdgeS004G003082E2AtanPositive.lo = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_044dff2506448bdc : q11EdgeS004G003082E2AtanPositive.hi = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E2AtanPositive_exact : atanP q11EdgeS004G003082E2AtanMagnitude = q11EdgeS004G003082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082E2AtanMagnitude q11EdgeS004G003082E2AtanReduced q11EdgeS004G003082E2AtanShifted q11EdgeS004G003082E2AtanPositive
    q11EdgeS004G003082E2AtanReduced_exact q11EdgeS004G003082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E2AtanMagnitude = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hInt5 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (49126824210836429209 : Int) * 1 ≤ (1 : Int) * 125234212410000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76107388199163570791 rfl
  have hBridge8 : q11EdgeS004G003082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082E2AtanShifted.lo = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f93395d7cc211cc1
  have hBridge10 : q11EdgeS004G003082E2AtanShifted.hi = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5848f71be4fb8024
  have hBridge11 : q11EdgeS004G003082E2AtanPositive.lo = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f485fd90870b726f
  have hBridge12 : q11EdgeS004G003082E2AtanPositive.hi = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_044dff2506448bdc
  have hInt13 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G003082E2AtanShifted.lo = q11EdgeS004G003082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt19 : (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G003082E2AtanShifted.hi = q11EdgeS004G003082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G003082E2AtanValue_exact : atanI q11EdgeS004G003082E2AtanArgument = q11EdgeS004G003082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082E2AtanArgument q11EdgeS004G003082E2AtanMagnitude q11EdgeS004G003082E2AtanPositive q11EdgeS004G003082E2AtanValue
    q11EdgeS004G003082E2AtanMagnitude_exact q11EdgeS004G003082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E2AtanArgument = N3.frac (49126824210836429209) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (49126824210836429209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49126824210836429209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082E2AtanPositive.lo = N3.frac (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f485fd90870b726f
  have hBridge10 : q11EdgeS004G003082E2AtanPositive.hi = N3.frac (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_044dff2506448bdc
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (411033923522 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3717183003818225046995904614628313896666821504568350769186794354824506898207612368953348365338156194203128131568991661167794153520977601036479108333651975804551168 rfl
  have hInt13 : (1432367282198169336862819234392152723240403789624285297211796811829095576413983137270881510165207639862385493907852257738333764532344822111962500900447542433843093 : Int) * 1099511627776 < ((411033923522 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114385126919730048093164403491312182414185317645602126126215867646590502325146680552680720434085557355840660729564021650086042763549246029632891666348024195448831 rfl
  have hBridge14 : (rdn q11EdgeS004G003082E2AtanPositive.lo) = N3.frac (411033923522) 1099511627776 := root129_rdn_cert (411033923522 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((411033923524 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 746758622345249653551841894907134250886695860085913043632458866870434219573198895321863209091026293824372704721488993769131106166475736038648321838657158162415615 rfl
  have hInt17 : (286473456440333846916469126142112199255075134631290830150836306374597290294844852489170684683873430831592827611077167864701379349832876384615697209145913367900591 : Int) * 1099511627776 ≤ (411033923524 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19555003802341365465971908716790964929505504356877535430143177623785260533352914579342608063422056487421053738222142794444933090429633374574078161342841837584384 rfl
  have hBridge18 : (rup q11EdgeS004G003082E2AtanPositive.hi) = N3.frac (411033923524) 1099511627776 := root129_rup_cert (411033923524 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082E2AtanValue.lo = N3.frac (205516961761) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082E2AtanValue.hi = N3.frac (102758480881) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (411033923522 : Int) * 549755813888 = (205516961761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082E2AtanPositive.lo) = q11EdgeS004G003082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (411033923524 : Int) * 274877906944 = (102758480881 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082E2AtanPositive.hi) = q11EdgeS004G003082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082E2 : EV := ⟨⟨((-129588213333 : Rat) / 1099511627776), ((-64794106665 : Rat) / 549755813888)⟩, ⟨((-257653993517 : Rat) / 549755813888), ((-257653993515 : Rat) / 549755813888)⟩, ⟨((205516961761 : Rat) / 549755813888), ((102758480881 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G003082E2AtU_exact : edge q11EdgeS004G003082E2U q11EdgeS004G003082Y = q11EdgeS004G003082E2 := by
  refine q11Edge082_exact q11EdgeS004G003082E2U q11EdgeS004G003082Y q11EdgeS004G003082E2LogArgument q11EdgeS004G003082E2AtanArgument q11EdgeS004G003082E2LogValue q11EdgeS004G003082E2AtanValue q11EdgeS004G003082E2
    q11EdgeS004G003082E2LogArgument_exact q11EdgeS004G003082E2AtanArgument_exact q11EdgeS004G003082E2LogValue_exact q11EdgeS004G003082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E2U = N3.frac (49126824210836429209) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (49126824210836429209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49126824210836429209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082E2LogValue.lo = N3.frac (-257653993517) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G003082E2LogValue.hi = N3.frac (-257653993515) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-257653993517 : Int) * (549755813888 : Int) = (-257653993517 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) = N3.frac (-257653993517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-257653993515 : Int) * (549755813888 : Int) = (-257653993515 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) = N3.frac (-257653993515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082E2AtanValue.lo = N3.frac (205516961761) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082E2AtanValue.hi = N3.frac (102758480881) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-257653993517 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-807409807405 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) - (1 : Rat)) = N3.frac (-807409807405) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23634395454325279095057809408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49126824210836429209 : Int) * (-807409807405 : Int) * (23634395454325279095057809408000 : Int) = (-7933095934898146484319321298529 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7933095934898146484319321298529) (23634395454325279095057809408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (205516961761 : Int) * (184643714486916242930139136 : Int) = (40215241942242065084390625 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.lo) = N3.frac (40215241942242065084390625) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23634395454325279095057809408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23634395454325279095057809408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7933095934898146484319321298529 : Int) * 184643714486916242930139136 + (40215241942242065084390625 : Int) * 23634395454325279095057809408000) * (23634395454325279095057809408000 : Int) = (-2785544966291162153517321298529 : Int) * 23634395454325279095057809408000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.lo)) = N3.frac (-2785544966291162153517321298529) (23634395454325279095057809408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-257653993515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-807409807403 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) - (1 : Rat)) = N3.frac (-807409807403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49126824210836429209 : Int) * (-807409807403 : Int) * (118171977271626395475289047040000 : Int) = (-39665479674392478773174933634227 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) - (1 : Rat))) = N3.frac (-39665479674392478773174933634227) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (92321857243458121465069568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (102758480881 : Int) * (92321857243458121465069568 : Int) = (20107620971218871770640625 : Int) * 42990714890630041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.hi) = N3.frac (20107620971218871770640625) (92321857243458121465069568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (92321857243458121465069568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-39665479674392478773174933634227 : Int) * 92321857243458121465069568 + (20107620971218871770640625 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (-13927724831232322906754933634227 : Int) * 118171977271626395475289047040000 * 92321857243458121465069568 := rfl
  have hBridge77 : ((q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.hi)) = N3.frac (-13927724831232322906754933634227) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23634395454325279095057809408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-129588213333 : Int) * 23634395454325279095057809408000 ≤ (-2785544966291162153517321298529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1550975968521046774743612522496 rfl
  have hInt80 : (-2785544966291162153517321298529 : Int) * 1099511627776 < ((-129588213333 : Int)+1) * 23634395454325279095057809408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22083419485804232320314196885503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.lo))) = N3.frac (-129588213333) 1099511627776 := root129_rdn_cert (-129588213333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-129588213330 : Int)-1) * 118171977271626395475289047040000 < (-13927724831232322906754933634227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17138426950561220619433932750847 rfl
  have hInt84 : (-13927724831232322906754933634227 : Int) * 1099511627776 ≤ (-129588213330 : Int) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101033550321065174855855114289152 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.hi))) = N3.frac (-129588213330) 1099511627776 := root129_rup_cert (-129588213330 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082E2.g.lo = N3.frac (-129588213333) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-129588213333 : Int) * 1099511627776 = (-129588213333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.lo))) = q11EdgeS004G003082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082E2.g.hi = N3.frac (-64794106665) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-129588213330 : Int) * 549755813888 = (-64794106665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E2AtanValue.hi))) = q11EdgeS004G003082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082E2.l.lo = N3.frac (-257653993517) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-257653993517 : Int) * 549755813888 = (-257653993517 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.lo) = q11EdgeS004G003082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082E2.l.hi = N3.frac (-257653993515) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-257653993515 : Int) * 549755813888 = (-257653993515 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E2LogValue.hi) = q11EdgeS004G003082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082E2.a.lo = N3.frac (205516961761) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205516961761 : Int) * 549755813888 = (205516961761 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082E2AtanValue.lo = q11EdgeS004G003082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082E2.a.hi = N3.frac (102758480881) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (102758480881 : Int) * 274877906944 = (102758480881 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G003082E2AtanValue.hi = q11EdgeS004G003082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082E2_exact : edge (q11EdgeS004G003082X - 2) q11EdgeS004G003082Y = q11EdgeS004G003082E2 := by
  rw [q11EdgeS004G003082E2U_exact]
  exact q11EdgeS004G003082E2AtU_exact

end Li2Lean.P0.Q11Data
end
