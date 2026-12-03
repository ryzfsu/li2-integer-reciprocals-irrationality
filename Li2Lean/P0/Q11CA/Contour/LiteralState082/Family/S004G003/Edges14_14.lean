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
def q11EdgeS004G003082E0U : Rat := ((479033973117136839209 : Rat) / 214953574453150205000)
def q11EdgeS004G003082E0LogArgument : Rat := ((245157155358342777963719933813875119745681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082E0AtanArgument : Rat := ((479033973117136839209 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082E0U_exact : q11EdgeS004G003082X = q11EdgeS004G003082E0U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082E0U = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479033973117136839209 : Int) * 214953574453150205000 = (479033973117136839209 : Int) * 214953574453150205000 := rfl
  have hBridge6 : q11EdgeS004G003082X = q11EdgeS004G003082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G003082E0LogArgument_exact : q11EdgeS004G003082E0U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082E0LogArgument := by
  have hBridge1 : q11EdgeS004G003082E0U = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479033973117136839209 : Int) * (479033973117136839209 : Int) * (46205039170185988452510448291542025000000 : Int) = (229473547400389779955619933813875119745681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082E0U * q11EdgeS004G003082E0U) = N3.frac (229473547400389779955619933813875119745681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0U ^ 2) = (q11EdgeS004G003082E0U * q11EdgeS004G003082E0U) := pow_two q11EdgeS004G003082E0U
  have hBridge8 : (q11EdgeS004G003082E0U ^ 2) = N3.frac (229473547400389779955619933813875119745681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((229473547400389779955619933813875119745681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (245157155358342777963719933813875119745681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082E0U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (245157155358342777963719933813875119745681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082E0LogArgument = N3.frac (245157155358342777963719933813875119745681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245157155358342777963719933813875119745681 : Int) * 46205039170185988452510448291542025000000 = (245157155358342777963719933813875119745681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082E0U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082E0AtanArgument_exact : q11EdgeS004G003082E0U / q11EdgeS004G003082Y = q11EdgeS004G003082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G003082E0U = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (479033973117136839209 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (479033973117136839209 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082E0U / q11EdgeS004G003082Y) = N3.frac (479033973117136839209) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082E0AtanArgument = N3.frac (479033973117136839209) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (479033973117136839209 : Int) * 125234212410000000000 = (479033973117136839209 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082E0U / q11EdgeS004G003082Y) = q11EdgeS004G003082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082E0LogK : Int := 2
def q11EdgeS004G003082E0LogDown : Rat := ((1458461824673 : Rat) / 1099511627776)
def q11EdgeS004G003082E0LogUp : Rat := ((729230912337 : Rat) / 549755813888)
def q11EdgeS004G003082E0LogY : Rat := ((358950196897 : Rat) / 2557973452449)
theorem q11EdgeS004G003082E0LogK_exact : logRed q11EdgeS004G003082E0LogArgument = q11EdgeS004G003082E0LogK := by
  have hBridge1 : q11EdgeS004G003082E0LogArgument = N3.frac (245157155358342777963719933813875119745681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2686424417941422388442494687766251444721 : Int) * 245157155358342777963719933813875119745681 + (-14253773618975157787334868332266679991694 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082E0LogArgument.num = (245157155358342777963719933813875119745681 : Int) ∧ q11EdgeS004G003082E0LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (2686424417941422388442494687766251444721) (-14253773618975157787334868332266679991694) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 245157155358342777963719933813875119745681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (245157155358342777963719933813875119745681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 245157155358342777963719933813875119745681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245157155358342777963719933813875119745681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (245157155358342777963719933813875119745681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082E0LogArgument / pow2z (2 : Int)) = N3.frac (245157155358342777963719933813875119745681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (184820156680743953810041793166168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184820156680743953810041793166168099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (245157155358342777963719933813875119745681 : Int) * 3 ≤ (4 : Int) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3809160647947481349007371223047040762957 rfl
  have hBridge42 : (q11EdgeS004G003082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (184820156680743953810041793166168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184820156680743953810041793166168099999999 rfl
  have hInt45 : (2 : Int) * 184820156680743953810041793166168100000000 ≤ (245157155358342777963719933813875119745681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365831152713540426271076215109289159237043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G003082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 245157155358342777963719933813875119745681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G003082E0LogDown_exact : rdn (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK) = q11EdgeS004G003082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G003082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogArgument = N3.frac (245157155358342777963719933813875119745681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245157155358342777963719933813875119745681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (245157155358342777963719933813875119745681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK) = N3.frac (245157155358342777963719933813875119745681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (184820156680743953810041793166168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1458461824673 : Int) * 184820156680743953810041793166168100000000 ≤ (245157155358342777963719933813875119745681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37610383757463008354427708515104155635456 rfl
  have hInt18 : (245157155358342777963719933813875119745681 : Int) * 1099511627776 < ((1458461824673 : Int)+1) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147209772923280945455614084651063944364543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK)) = N3.frac (1458461824673) 1099511627776 := root129_rdn_cert (1458461824673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082E0LogDown = N3.frac (1458461824673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458461824673 : Int) * 1099511627776 = (1458461824673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK)) = q11EdgeS004G003082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082E0LogUp_exact : rup (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK) = q11EdgeS004G003082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G003082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogArgument = N3.frac (245157155358342777963719933813875119745681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245157155358342777963719933813875119745681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (245157155358342777963719933813875119745681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK) = N3.frac (245157155358342777963719933813875119745681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (184820156680743953810041793166168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1458461824674 : Int)-1) * 184820156680743953810041793166168100000000 < (245157155358342777963719933813875119745681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37610383757463008354427708515104155635455 rfl
  have hInt18 : (245157155358342777963719933813875119745681 : Int) * 1099511627776 ≤ (1458461824674 : Int) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147209772923280945455614084651063944364544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK)) = N3.frac (1458461824674) 1099511627776 := root129_rup_cert (1458461824674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082E0LogUp = N3.frac (729230912337) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458461824674 : Int) * 549755813888 = (729230912337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082E0LogArgument / pow2z q11EdgeS004G003082E0LogK)) = q11EdgeS004G003082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082E0LogY_exact : logCoordinate q11EdgeS004G003082E0LogDown = q11EdgeS004G003082E0LogY := by
  have hBridge1 : q11EdgeS004G003082E0LogDown = N3.frac (1458461824673) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1458461824673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (358950196897 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082E0LogDown - (1 : Rat)) = N3.frac (358950196897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1458461824673 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2557973452449 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082E0LogDown + (1 : Rat)) = N3.frac (2557973452449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358950196897 : Int) * 1099511627776 * (2557973452449 : Int) = (358950196897 : Int) * 1099511627776 * (2557973452449 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082E0LogDown - (1 : Rat)) / (q11EdgeS004G003082E0LogDown + (1 : Rat))) = N3.frac (358950196897) (2557973452449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082E0LogDown = ((q11EdgeS004G003082E0LogDown - (1 : Rat)) / (q11EdgeS004G003082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082E0LogDown = N3.frac (358950196897) (2557973452449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt23 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358950196897 : Int) * 2557973452449 = (358950196897 : Int) * 2557973452449 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082E0LogDown = q11EdgeS004G003082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082E0LogH0 : Rat := ((1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484 : Rat) / 1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795)
def q11EdgeS004G003082E0LogH1 : Rat := ((79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121 : Rat) / 235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795)
def q11EdgeS004G003082E0LogH2 : Rat := ((7292984878725231567472788529269471776614306355530622189303445781424127460384 : Rat) / 35951388833442358345224540599816975254635836862785588657162267993986681842795)
def q11EdgeS004G003082E0LogH3 : Rat := ((159427090928433528618979864742193788031602993127485 : Rat) / 1098888433219066879509852333735909132934378184850159)
def q11EdgeS004G003082E0LogH4 : Rat := ((2708708044905332471145596 : Rat) / 23991836672590807035024537)
def q11EdgeS004G003082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082E0LogP1 : Rat := ((128845243852395068428609 : Rat) / 6543228183433856464097601)
def q11EdgeS004G003082E0LogP2 : Rat := ((16601096863383149173948862195387019584529674881 : Rat) / 42813835060483125175708532483217238945495253955201)
def q11EdgeS004G003082E0LogP3 : Rat := ((2138972373579832754276136094838226421271080722528580128313566329070529 : Rat) / 280140692208641753339412004673898508477681845684043547977887802550545572801)
def q11EdgeS004G003082E0LogP4 : Rat := ((275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161 : Rat) / 1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401)
def q11EdgeS004G003082E0LogP5 : Rat := ((35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049 : Rat) / 11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001)
def q11EdgeS004G003082E0LogP6 : Rat := ((4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841 : Rat) / 78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601)
theorem q11EdgeS004G003082E0LogH6_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 6 0 = q11EdgeS004G003082E0LogH6 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082E0LogH5_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 5 1 = q11EdgeS004G003082E0LogH5 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128845243852395068428609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6543228183433856464097601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH6)) = q11EdgeS004G003082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 5 0 q11EdgeS004G003082E0LogH6 q11EdgeS004G003082E0LogH5 q11EdgeS004G003082E0LogH6_exact hBridge32
theorem q11EdgeS004G003082E0LogH4_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 4 2 = q11EdgeS004G003082E0LogH4 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH4 = N3.frac (2708708044905332471145596) (23991836672590807035024537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71975510017772421105073611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128845243852395068428609 : Int) * (1 : Int) * (71975510017772421105073611 : Int) = (128845243852395068428609 : Int) * 6543228183433856464097601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH5) = N3.frac (128845243852395068428609) (71975510017772421105073611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71975510017772421105073611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23991836672590807035024537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71975510017772421105073611 + (128845243852395068428609 : Int) * 9) * (23991836672590807035024537 : Int) = (2708708044905332471145596 : Int) * 9 * 71975510017772421105073611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH5)) = N3.frac (2708708044905332471145596) (23991836672590807035024537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23991836672590807035024537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23991836672590807035024537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2708708044905332471145596 : Int) * 23991836672590807035024537 = (2708708044905332471145596 : Int) * 23991836672590807035024537 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH5)) = q11EdgeS004G003082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 4 1 q11EdgeS004G003082E0LogH5 q11EdgeS004G003082E0LogH4 q11EdgeS004G003082E0LogH5_exact hBridge32
theorem q11EdgeS004G003082E0LogH3_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 3 3 = q11EdgeS004G003082E0LogH3 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH3 = N3.frac (159427090928433528618979864742193788031602993127485) (1098888433219066879509852333735909132934378184850159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E0LogH4 = N3.frac (2708708044905332471145596) (23991836672590807035024537) := rfl
  have hInt19 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23991836672590807035024537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156984061888438125644264619105129876133482597835737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128845243852395068428609 : Int) * (2708708044905332471145596 : Int) * (156984061888438125644264619105129876133482597835737 : Int) = (349004148570771853530749376723415985445770755964 : Int) * 6543228183433856464097601 * 23991836672590807035024537 := rfl
  have hBridge23 : ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH4) = N3.frac (349004148570771853530749376723415985445770755964) (156984061888438125644264619105129876133482597835737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156984061888438125644264619105129876133482597835737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1098888433219066879509852333735909132934378184850159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156984061888438125644264619105129876133482597835737 + (349004148570771853530749376723415985445770755964 : Int) * 7) * (1098888433219066879509852333735909132934378184850159 : Int) = (159427090928433528618979864742193788031602993127485 : Int) * 7 * 156984061888438125644264619105129876133482597835737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH4)) = N3.frac (159427090928433528618979864742193788031602993127485) (1098888433219066879509852333735909132934378184850159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1098888433219066879509852333735909132934378184850159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1098888433219066879509852333735909132934378184850159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159427090928433528618979864742193788031602993127485 : Int) * 1098888433219066879509852333735909132934378184850159 = (159427090928433528618979864742193788031602993127485 : Int) * 1098888433219066879509852333735909132934378184850159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH4)) = q11EdgeS004G003082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 3 2 q11EdgeS004G003082E0LogH4 q11EdgeS004G003082E0LogH3 q11EdgeS004G003082E0LogH4_exact hBridge32
theorem q11EdgeS004G003082E0LogH2_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 2 4 = q11EdgeS004G003082E0LogH2 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH2 = N3.frac (7292984878725231567472788529269471776614306355530622189303445781424127460384) (35951388833442358345224540599816975254635836862785588657162267993986681842795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E0LogH3 = N3.frac (159427090928433528618979864742193788031602993127485) (1098888433219066879509852333735909132934378184850159) := rfl
  have hInt19 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1098888433219066879509852333735909132934378184850159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7190277766688471669044908119963395050927167372557117731432453598797336368559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128845243852395068428609 : Int) * (159427090928433528618979864742193788031602993127485 : Int) * (7190277766688471669044908119963395050927167372557117731432453598797336368559 : Int) = (20541422407351979685576081861215345137427796594700891574198436525358218365 : Int) * 6543228183433856464097601 * 1098888433219066879509852333735909132934378184850159 := rfl
  have hBridge23 : ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH3) = N3.frac (20541422407351979685576081861215345137427796594700891574198436525358218365) (7190277766688471669044908119963395050927167372557117731432453598797336368559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7190277766688471669044908119963395050927167372557117731432453598797336368559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35951388833442358345224540599816975254635836862785588657162267993986681842795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7190277766688471669044908119963395050927167372557117731432453598797336368559 + (20541422407351979685576081861215345137427796594700891574198436525358218365 : Int) * 5) * (35951388833442358345224540599816975254635836862785588657162267993986681842795 : Int) = (7292984878725231567472788529269471776614306355530622189303445781424127460384 : Int) * 5 * 7190277766688471669044908119963395050927167372557117731432453598797336368559 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH3)) = N3.frac (7292984878725231567472788529269471776614306355530622189303445781424127460384) (35951388833442358345224540599816975254635836862785588657162267993986681842795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35951388833442358345224540599816975254635836862785588657162267993986681842795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35951388833442358345224540599816975254635836862785588657162267993986681842795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7292984878725231567472788529269471776614306355530622189303445781424127460384 : Int) * 35951388833442358345224540599816975254635836862785588657162267993986681842795 = (7292984878725231567472788529269471776614306355530622189303445781424127460384 : Int) * 35951388833442358345224540599816975254635836862785588657162267993986681842795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH3)) = q11EdgeS004G003082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 2 3 q11EdgeS004G003082E0LogH3 q11EdgeS004G003082E0LogH2 q11EdgeS004G003082E0LogH3_exact hBridge32
theorem q11EdgeS004G003082E0LogH1_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 1 5 = q11EdgeS004G003082E0LogH1 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH1 = N3.frac (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121) (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E0LogH2 = N3.frac (7292984878725231567472788529269471776614306355530622189303445781424127460384) (35951388833442358345224540599816975254635836862785588657162267993986681842795) := rfl
  have hInt19 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35951388833442358345224540599816975254635836862785588657162267993986681842795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128845243852395068428609 : Int) * (7292984878725231567472788529269471776614306355530622189303445781424127460384 : Int) * (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) = (939666415111182336292106805098594646998727823747678914320232582316160574122642209677100832779725856 : Int) * 6543228183433856464097601 * 35951388833442358345224540599816975254635836862785588657162267993986681842795 := rfl
  have hBridge23 : ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH2) = N3.frac (939666415111182336292106805098594646998727823747678914320232582316160574122642209677100832779725856) (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 + (939666415111182336292106805098594646998727823747678914320232582316160574122642209677100832779725856 : Int) * 3) * (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) = (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121 : Int) * 3 * 235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH2)) = N3.frac (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121) (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121 : Int) * 235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 = (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121 : Int) * 235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH2)) = q11EdgeS004G003082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 1 4 q11EdgeS004G003082E0LogH2 q11EdgeS004G003082E0LogH1 q11EdgeS004G003082E0LogH2_exact hBridge32
theorem q11EdgeS004G003082E0LogH0_exact : hsum (q11EdgeS004G003082E0LogY ^ 2) 0 6 = q11EdgeS004G003082E0LogH0 := by
  have hBridge1 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt2 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge6 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge8 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082E0LogH0 = N3.frac (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484) (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082E0LogH1 = N3.frac (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121) (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795) := rfl
  have hInt19 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128845243852395068428609 : Int) * (79352379964634273826003351990752919718818761650615514907182231829333559662472558562135146403252604121 : Int) * (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) = (10224176746811211767167355263371772552805936086158314502401411788804094440175287974084214814245528964701688278648570627697689 : Int) * 6543228183433856464097601 * 235238140648569274469133735556962975215460101480603507978585997741052197265049749057374136711418634795 := rfl
  have hBridge23 : ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH1) = N3.frac (10224176746811211767167355263371772552805936086158314502401411788804094440175287974084214814245528964701688278648570627697689) (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 + (10224176746811211767167355263371772552805936086158314502401411788804094440175287974084214814245528964701688278648570627697689 : Int) * 1) * (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) = (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484 : Int) * 1 * 1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH1)) = N3.frac (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484) (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484 : Int) * 1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 = (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484 : Int) * 1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082E0LogY ^ 2) * q11EdgeS004G003082E0LogH1)) = q11EdgeS004G003082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 0 5 q11EdgeS004G003082E0LogH1 q11EdgeS004G003082E0LogH0 q11EdgeS004G003082E0LogH1_exact hBridge32
theorem q11EdgeS004G003082E0LogP0_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082E0LogP0 := by
  have hBridge1 : q11EdgeS004G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082E0LogP1_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082E0LogP1 := by
  have hBridge1 : q11EdgeS004G003082E0LogP1 = N3.frac (128845243852395068428609) (6543228183433856464097601) := rfl
  have hBridge2 : q11EdgeS004G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt4 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge8 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge10 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (128845243852395068428609 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 1 * 6543228183433856464097601 := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogP0 * (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128845243852395068428609 : Int) * 6543228183433856464097601 = (128845243852395068428609 : Int) * 6543228183433856464097601 := rfl
  have hBridge19 : (q11EdgeS004G003082E0LogP0 * (q11EdgeS004G003082E0LogY ^ 2)) = q11EdgeS004G003082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 0 q11EdgeS004G003082E0LogP0 q11EdgeS004G003082E0LogP1 q11EdgeS004G003082E0LogP0_exact hBridge19
theorem q11EdgeS004G003082E0LogP2_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082E0LogP2 := by
  have hBridge1 : q11EdgeS004G003082E0LogP2 = N3.frac (16601096863383149173948862195387019584529674881) (42813835060483125175708532483217238945495253955201) := rfl
  have hBridge2 : q11EdgeS004G003082E0LogP1 = N3.frac (128845243852395068428609) (6543228183433856464097601) := rfl
  have hBridge3 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt4 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge8 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge10 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge9.trans hBridge8
  have hInt11 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42813835060483125175708532483217238945495253955201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128845243852395068428609 : Int) * (128845243852395068428609 : Int) * (42813835060483125175708532483217238945495253955201 : Int) = (16601096863383149173948862195387019584529674881 : Int) * 6543228183433856464097601 * 6543228183433856464097601 := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogP1 * (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (16601096863383149173948862195387019584529674881) (42813835060483125175708532483217238945495253955201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42813835060483125175708532483217238945495253955201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42813835060483125175708532483217238945495253955201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16601096863383149173948862195387019584529674881 : Int) * 42813835060483125175708532483217238945495253955201 = (16601096863383149173948862195387019584529674881 : Int) * 42813835060483125175708532483217238945495253955201 := rfl
  have hBridge19 : (q11EdgeS004G003082E0LogP1 * (q11EdgeS004G003082E0LogY ^ 2)) = q11EdgeS004G003082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 1 q11EdgeS004G003082E0LogP1 q11EdgeS004G003082E0LogP2 q11EdgeS004G003082E0LogP1_exact hBridge19
theorem q11EdgeS004G003082E0LogP3_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082E0LogP3 := by
  have hBridge1 : q11EdgeS004G003082E0LogP3 = N3.frac (2138972373579832754276136094838226421271080722528580128313566329070529) (280140692208641753339412004673898508477681845684043547977887802550545572801) := rfl
  have hBridge2 : q11EdgeS004G003082E0LogP2 = N3.frac (16601096863383149173948862195387019584529674881) (42813835060483125175708532483217238945495253955201) := rfl
  have hBridge3 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt4 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge8 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge10 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge9.trans hBridge8
  have hInt11 : (42813835060483125175708532483217238945495253955201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280140692208641753339412004673898508477681845684043547977887802550545572801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16601096863383149173948862195387019584529674881 : Int) * (128845243852395068428609 : Int) * (280140692208641753339412004673898508477681845684043547977887802550545572801 : Int) = (2138972373579832754276136094838226421271080722528580128313566329070529 : Int) * 42813835060483125175708532483217238945495253955201 * 6543228183433856464097601 := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogP2 * (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (2138972373579832754276136094838226421271080722528580128313566329070529) (280140692208641753339412004673898508477681845684043547977887802550545572801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280140692208641753339412004673898508477681845684043547977887802550545572801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280140692208641753339412004673898508477681845684043547977887802550545572801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2138972373579832754276136094838226421271080722528580128313566329070529 : Int) * 280140692208641753339412004673898508477681845684043547977887802550545572801 = (2138972373579832754276136094838226421271080722528580128313566329070529 : Int) * 280140692208641753339412004673898508477681845684043547977887802550545572801 := rfl
  have hBridge19 : (q11EdgeS004G003082E0LogP2 * (q11EdgeS004G003082E0LogY ^ 2)) = q11EdgeS004G003082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 2 q11EdgeS004G003082E0LogP2 q11EdgeS004G003082E0LogP3 q11EdgeS004G003082E0LogP2_exact hBridge19
theorem q11EdgeS004G003082E0LogP4_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082E0LogP4 := by
  have hBridge1 : q11EdgeS004G003082E0LogP4 = N3.frac (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161) (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401) := rfl
  have hBridge2 : q11EdgeS004G003082E0LogP3 = N3.frac (2138972373579832754276136094838226421271080722528580128313566329070529) (280140692208641753339412004673898508477681845684043547977887802550545572801) := rfl
  have hBridge3 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt4 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge8 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge10 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge9.trans hBridge8
  have hInt11 : (280140692208641753339412004673898508477681845684043547977887802550545572801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2138972373579832754276136094838226421271080722528580128313566329070529 : Int) * (128845243852395068428609 : Int) * (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 : Int) = (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161 : Int) * 280140692208641753339412004673898508477681845684043547977887802550545572801 * 6543228183433856464097601 := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogP3 * (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161) (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161 : Int) * 1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 = (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161 : Int) * 1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 := rfl
  have hBridge19 : (q11EdgeS004G003082E0LogP3 * (q11EdgeS004G003082E0LogY ^ 2)) = q11EdgeS004G003082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 3 q11EdgeS004G003082E0LogP3 q11EdgeS004G003082E0LogP4 q11EdgeS004G003082E0LogP3_exact hBridge19
theorem q11EdgeS004G003082E0LogP5_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082E0LogP5 := by
  have hBridge1 : q11EdgeS004G003082E0LogP5 = N3.frac (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049) (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001) := rfl
  have hBridge2 : q11EdgeS004G003082E0LogP4 = N3.frac (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161) (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401) := rfl
  have hBridge3 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt4 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge8 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge10 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge9.trans hBridge8
  have hInt11 : (1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (275596417067429833868553798318015183252117639398087368185347461685253569750480294487562364161 : Int) * (128845243852395068428609 : Int) * (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 : Int) = (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049 : Int) * 1833024472586254086772470666677633573107481310238468893339631151228978160506881161486032234114950401 * 6543228183433856464097601 := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogP4 * (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049) (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049 : Int) * 11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 = (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049 : Int) * 11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 := rfl
  have hBridge19 : (q11EdgeS004G003082E0LogP4 * (q11EdgeS004G003082E0LogY ^ 2)) = q11EdgeS004G003082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 4 q11EdgeS004G003082E0LogP4 q11EdgeS004G003082E0LogP5 q11EdgeS004G003082E0LogP4_exact hBridge19
theorem q11EdgeS004G003082E0LogP6_exact : (q11EdgeS004G003082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082E0LogP6 := by
  have hBridge1 : q11EdgeS004G003082E0LogP6 = N3.frac (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841) (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601) := rfl
  have hBridge2 : q11EdgeS004G003082E0LogP5 = N3.frac (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049) (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001) := rfl
  have hBridge3 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hInt4 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge8 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge10 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge9.trans hBridge8
  have hInt11 : (11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35509287561899371115114762751326309207318440209340386746310613319334800708500784300119774217547891216275975288682049 : Int) * (128845243852395068428609 : Int) * (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 : Int) = (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841 : Int) * 11993897389950358155249199729387435252415423236752617161243707933745095310915417440309019680941572564195682165595095338088001 * 6543228183433856464097601 := rfl
  have hBridge15 : (q11EdgeS004G003082E0LogP5 * (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841) (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841 : Int) * 78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 = (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841 : Int) * 78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 := rfl
  have hBridge19 : (q11EdgeS004G003082E0LogP5 * (q11EdgeS004G003082E0LogY ^ 2)) = q11EdgeS004G003082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0LogY ^ 2) 5 q11EdgeS004G003082E0LogP5 q11EdgeS004G003082E0LogP6 q11EdgeS004G003082E0LogP5_exact hBridge19
def q11EdgeS004G003082E0LogPositive : QI := ⟨((458719162131 : Rat) / 274877906944), ((1834876648563 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082E0LogPositive_exact : logPos q11EdgeS004G003082E0LogArgument q11EdgeS004G003082E0LogK = q11EdgeS004G003082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082E0LogArgument q11EdgeS004G003082E0LogK q11EdgeS004G003082E0LogDown q11EdgeS004G003082E0LogUp q11EdgeS004G003082E0LogY q11EdgeS004G003082E0LogH0 q11EdgeS004G003082E0LogP6 q11EdgeS004G003082E0LogPositive
    q11EdgeS004G003082E0LogDown_exact q11EdgeS004G003082E0LogUp_exact q11EdgeS004G003082E0LogY_exact q11EdgeS004G003082E0LogH0_exact q11EdgeS004G003082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E0LogDown = N3.frac (1458461824673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082E0LogUp = N3.frac (729230912337) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082E0LogY = N3.frac (358950196897) (2557973452449) := rfl
  have hBridge7 : q11EdgeS004G003082E0LogH0 = N3.frac (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484) (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795) := rfl
  have hBridge8 : q11EdgeS004G003082E0LogP6 = N3.frac (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841) (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1458461824673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458461824672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2557973452449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557973452448 rfl
  have hInt15 : (0 : Int) * 2557973452449 ≤ (358950196897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358950196897 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G003082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358950196897 : Int) * (1549441008457107175024147987201425963279451918136077516862010596619424659340987192813741740535080674703147566196685805682324484 : Int) * (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) = (556172155065964862653949360735618085518327157849189349916873541235842924045304503122847901212374694320474425911946711378515454964443926148 : Int) * 2557973452449 * 1539216831710295963256980631938054190726645982049919202359609184830620564900811904839657525720835145738445877918037235054626795 := rfl
  have hBridge21 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0) = N3.frac (556172155065964862653949360735618085518327157849189349916873541235842924045304503122847901212374694320474425911946711378515454964443926148) (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (556172155065964862653949360735618085518327157849189349916873541235842924045304503122847901212374694320474425911946711378515454964443926148 : Int) * (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) = (1112344310131929725307898721471236171036654315698378699833747082471685848090609006245695802424749388640948851823893422757030909928887852296 : Int) * 1 * 3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) = N3.frac (1112344310131929725307898721471236171036654315698378699833747082471685848090609006245695802424749388640948851823893422757030909928887852296) (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (200746705988705631977679398362744998804698407554436504031380563325530489331616985618065066968523804924835020836893206069988686968539178932645213536225827017186849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358950196897 : Int) * (4575202814937743614050511463025598459608961582197879002976552862061636808048894547715261046588832918300061425295380522422191280241056339841 : Int) * (200746705988705631977679398362744998804698407554436504031380563325530489331616985618065066968523804924835020836893206069988686968539178932645213536225827017186849 : Int) = (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * 2557973452449 * 78478807431136954364723760961450365409424582834022652061091208131154809530340847391617896466615623582056083766013230875020334771502174534781190985601 := rfl
  have hBridge31 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) = N3.frac (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377) (200746705988705631977679398362744998804698407554436504031380563325530489331616985618065066968523804924835020836893206069988686968539178932645213536225827017186849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2557973452449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (358950196897 : Int) * (358950196897 : Int) * (6543228183433856464097601 : Int) = (128845243852395068428609 : Int) * 2557973452449 * 2557973452449 := rfl
  have hBridge36 : (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) = N3.frac (128845243852395068428609) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G003082E0LogY ^ 2) = (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogY) := pow_two q11EdgeS004G003082E0LogY
  have hBridge38 : (q11EdgeS004G003082E0LogY ^ 2) = N3.frac (128845243852395068428609) (6543228183433856464097601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6543228183433856464097601 - (128845243852395068428609 : Int) * 1) * (6543228183433856464097601 : Int) = (6414382939581461395668992 : Int) * 1 * 6543228183433856464097601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2)) = N3.frac (6414382939581461395668992) (6543228183433856464097601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (200746705988705631977679398362744998804698407554436504031380563325530489331616985618065066968523804924835020836893206069988686968539178932645213536225827017186849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6543228183433856464097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (196793724744498760317303201877994749863794090790372279552987758251537233825092436649994905785212177347759070421555594877983817691324653924923622856205105163665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6414382939581461395668992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * 6543228183433856464097601 * (196793724744498760317303201877994749863794090790372279552987758251537233825092436649994905785212177347759070421555594877983817691324653924923622856205105163665408 : Int) = (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * 200746705988705631977679398362744998804698407554436504031380563325530489331616985618065066968523804924835020836893206069988686968539178932645213536225827017186849 * (6414382939581461395668992 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))) = N3.frac (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377) (196793724744498760317303201877994749863794090790372279552987758251537233825092436649994905785212177347759070421555594877983817691324653924923622856205105163665408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (196793724744498760317303201877994749863794090790372279552987758251537233825092436649994905785212177347759070421555594877983817691324653924923622856205105163665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * (98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 : Int) = (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * 1 * 196793724744498760317303201877994749863794090790372279552987758251537233825092436649994905785212177347759070421555594877983817691324653924923622856205105163665408 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2)))) = N3.frac (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377) (98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G003082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G003082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G003082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((729230912337 : Int) * 1099511627776 - (1458461824673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G003082E0LogUp - q11EdgeS004G003082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1458461824673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1458461824673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1458461824673 : Int) = (1 : Int) * 1099511627776 * (1458461824673 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G003082E0LogUp - q11EdgeS004G003082E0LogDown) / q11EdgeS004G003082E0LogDown) = N3.frac (1) (1458461824673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1112344310131929725307898721471236171036654315698378699833747082471685848090609006245695802424749388640948851823893422757030909928887852296 : Int) * 98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 - (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * 3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955) * (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) = (1528929078306266612150901930472028935255908310962819336167474064129485478924981154797374766490531380187872784545709299598438385026597005262938015201294014381508329 : Int) * 3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 * 98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) = N3.frac (1528929078306266612150901930472028935255908310962819336167474064129485478924981154797374766490531380187872784545709299598438385026597005262938015201294014381508329) (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G003082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1528929078306266612150901930472028935255908310962819336167474064129485478924981154797374766490531380187872784545709299598438385026597005262938015201294014381508329 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720) * (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 : Int) = (861293309071152293662627394345776600085917923116922502367102788851885978286345647862643251770035457484980955877471347731581935745274915433719861147190034318683210376913072773273 : Int) * 5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogK : Rat) * L2.lo)) = N3.frac (861293309071152293662627394345776600085917923116922502367102788851885978286345647862643251770035457484980955877471347731581935745274915433719861147190034318683210376913072773273) (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1112344310131929725307898721471236171036654315698378699833747082471685848090609006245695802424749388640948851823893422757030909928887852296 : Int) * 98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 + (1642269951265611723060335465356594102427896661555637318134215698911353413599253292305582714164815866225242163136971294907984283404723678809197095673377 : Int) * 3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955) * (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) = (1528929078486916306790119220008665836445133662229887968938594169124249205805230030293292628644145478746002529830485937543505227466475276437457619870305694905579799 : Int) * 3937275793077597186512046797678110232156291342722425904321309773751553045690468499465858812838909695116150471889734478402417829917373770955 * 98396862372249380158651600938997374931897045395186139776493879125768616912546218324997452892606088673879535210777797438991908845662326962461811428102552581832704 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) = N3.frac (1528929078486916306790119220008665836445133662229887968938594169124249205805230030293292628644145478746002529830485937543505227466475276437457619870305694905579799) (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1458461824673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1528929078486916306790119220008665836445133662229887968938594169124249205805230030293292628644145478746002529830485937543505227466475276437457619870305694905579799 : Int) * 1458461824673 + (1 : Int) * 5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720) * (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) = (1528929078490626947232619040210283577970575274045866590498030767293449096212540237465414175091313271840153076567525560242991883884017567361011794567293471568476439 : Int) * 5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 * 1458461824673 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogUp - q11EdgeS004G003082E0LogDown) / q11EdgeS004G003082E0LogDown)) = N3.frac (1528929078490626947232619040210283577970575274045866590498030767293449096212540237465414175091313271840153076567525560242991883884017567361011794567293471568476439) (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G003082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1528929078490626947232619040210283577970575274045866590498030767293449096212540237465414175091313271840153076567525560242991883884017567361011794567293471568476439 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720) * (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 : Int) = (861293309088734265316807993997037173905280433720477892302888595332048989137535586347967535032399079737257377599883736571177754048440934855904127174547356358558136873141412996967 : Int) * 5411827430473715908725838051644855621254337496735237687707163351917273930190042007874859909093334877063374436592778859144554986511427982935399628545640392000798720 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogUp - q11EdgeS004G003082E0LogDown) / q11EdgeS004G003082E0LogDown)) + ((q11EdgeS004G003082E0LogK : Rat) * L2.hi)) = N3.frac (861293309088734265316807993997037173905280433720477892302888595332048989137535586347967535032399079737257377599883736571177754048440934855904127174547356358558136873141412996967) (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1834876648524 : Int) * 516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 ≤ (861293309071152293662627394345776600085917923116922502367102788851885978286345647862643251770035457484980955877471347731581935745274915433719861147190034318683210376913072773273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321138624087811650116902837042790006127947892153833315127781625160505902008156950995351225967942535976107168894973017574857142614316888481340049977600119073147134995342817230848 rfl
  have hInt114 : (861293309071152293662627394345776600085917923116922502367102788851885978286345647862643251770035457484980955877471347731581935745274915433719861147190034318683210376913072773273 : Int) * 1099511627776 < ((1834876648524 : Int)+1) * 516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194973458438749696769335075292115200671972904882837149169242467696594959559344308605751594342014479735045330932676943815118880726998188626604403123142258398852865004657182769151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogK : Rat) * L2.lo))) = N3.frac (1834876648524) 1099511627776 := root129_rdn_cert (1834876648524 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1834876648563 : Int)-1) * 516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 < (861293309088734265316807993997037173905280433720477892302888595332048989137535586347967535032399079737257377599883736571177754048440934855904127174547356358558136873141412996967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40461761078082946477153618775475568076204606034615868521827211407673732995319663175382033997599708466603450016928429192572524900597263534916935804510986453521818931868720955391 rfl
  have hInt118 : (861293309088734265316807993997037173905280433720477892302888595332048989137535586347967535032399079737257377599883736571177754048440934855904127174547356358558136873141412996967 : Int) * 1099511627776 ≤ (1834876648563 : Int) * 516112082526561346886237912334905206799920797036670464297024092857100861567501259601102820309957015711152499827649961389976023341315077107944453100742377472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475650321448478400409084293559429638723716191002054595775196881449427128572181596425720786312357307244549049810721532197403498440717813573027517296231391018478181068131279044608 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogUp - q11EdgeS004G003082E0LogDown) / q11EdgeS004G003082E0LogDown)) + ((q11EdgeS004G003082E0LogK : Rat) * L2.hi))) = N3.frac (1834876648563) 1099511627776 := root129_rup_cert (1834876648563 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G003082E0LogPositive.lo = N3.frac (458719162131) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G003082E0LogPositive.hi = N3.frac (1834876648563) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1834876648524 : Int) * 274877906944 = (458719162131 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogK : Rat) * L2.lo))) = q11EdgeS004G003082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1834876648563 : Int) * 1099511627776 = (1834876648563 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082E0LogY * q11EdgeS004G003082E0LogP6) / ((1 : Rat) - (q11EdgeS004G003082E0LogY ^ 2))))) + ((q11EdgeS004G003082E0LogUp - q11EdgeS004G003082E0LogDown) / q11EdgeS004G003082E0LogDown)) + ((q11EdgeS004G003082E0LogK : Rat) * L2.hi))) = q11EdgeS004G003082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G003082E0LogValue : QI := ⟨((458719162131 : Rat) / 274877906944), ((1834876648563 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082E0LogValue_exact : logI q11EdgeS004G003082E0LogArgument = q11EdgeS004G003082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082E0LogArgument q11EdgeS004G003082E0LogK q11EdgeS004G003082E0LogPositive q11EdgeS004G003082E0LogValue q11EdgeS004G003082E0LogK_exact q11EdgeS004G003082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E0LogArgument = N3.frac (245157155358342777963719933813875119745681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (245157155358342777963719933813875119745681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245157155358342777963719933813875119745680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082E0LogPositive.lo = N3.frac (458719162131) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G003082E0LogPositive.hi = N3.frac (1834876648563) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082E0LogValue.lo = N3.frac (458719162131) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G003082E0LogValue.hi = N3.frac (1834876648563) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (458719162131 : Int) * 274877906944 = (458719162131 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G003082E0LogPositive.lo = q11EdgeS004G003082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1834876648563 : Int) * 1099511627776 = (1834876648563 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082E0LogPositive.hi = q11EdgeS004G003082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082E0AtanMagnitude : Rat := ((479033973117136839209 : Rat) / 125234212410000000000)
def q11EdgeS004G003082E0AtanReduced : Rat := ((125234212410000000000 : Rat) / 479033973117136839209)
def q11EdgeS004G003082E0AtanRatio : Rat := ((21902876522863160791 : Rat) / 2041370104878547356836)
def q11EdgeS004G003082E0AtanDown : Rat := ((5898603923 : Rat) / 549755813888)
def q11EdgeS004G003082E0AtanUp : Rat := ((11797207847 : Rat) / 1099511627776)
def q11EdgeS004G003082E0AtanIndex : Nat := 1
theorem q11EdgeS004G003082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082E0AtanArgument = q11EdgeS004G003082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082E0AtanArgument = N3.frac (479033973117136839209) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (479033973117136839209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479033973117136839209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082E0AtanMagnitude = N3.frac (479033973117136839209) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479033973117136839209 : Int) * 125234212410000000000 = (479033973117136839209 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082E0AtanArgument = q11EdgeS004G003082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082E0AtanMagnitude = q11EdgeS004G003082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G003082E0AtanMagnitude = N3.frac (479033973117136839209) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (479033973117136839209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353799760707136839208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (479033973117136839209 : Int) = (125234212410000000000 : Int) * 1 * (479033973117136839209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082E0AtanMagnitude) = N3.frac (125234212410000000000) (479033973117136839209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082E0AtanReduced = N3.frac (125234212410000000000) (479033973117136839209) := rfl
  have hInt14 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 479033973117136839209 = (125234212410000000000 : Int) * 479033973117136839209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082E0AtanMagnitude) = q11EdgeS004G003082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082E0AtanIndex_exact : atIdx q11EdgeS004G003082E0AtanReduced = q11EdgeS004G003082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G003082E0AtanReduced = N3.frac (125234212410000000000) (479033973117136839209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (479033973117136839209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479033973117136839208 rfl
  have hInt12 : (1 : Int) * 479033973117136839209 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522839726162863160791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (479033973117136839209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479033973117136839208 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (125234212410000000000 : Int) * 8 < (3 : Int) * 479033973117136839209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435228220071410517626 rfl
  have hBridge25 : q11EdgeS004G003082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082E0AtanIndex]
theorem q11EdgeS004G003082E0AtanRatio_exact : (q11EdgeS004G003082E0AtanReduced - (q11EdgeS004G003082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082E0AtanReduced * ((q11EdgeS004G003082E0AtanIndex : Rat) / 4)) = q11EdgeS004G003082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G003082E0AtanReduced = N3.frac (125234212410000000000) (479033973117136839209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1916135892468547356836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 4 - (1 : Int) * 479033973117136839209) * (1916135892468547356836 : Int) = (21902876522863160791 : Int) * 479033973117136839209 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082E0AtanReduced - ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (21902876522863160791) (1916135892468547356836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (1 : Int) * (479033973117136839209 : Int) = (31308553102500000000 : Int) * 479033973117136839209 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082E0AtanReduced * ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (31308553102500000000) (479033973117136839209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 479033973117136839209 + (31308553102500000000 : Int) * 1) * (479033973117136839209 : Int) = (510342526219636839209 : Int) * 1 * 479033973117136839209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082E0AtanReduced * ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (510342526219636839209) (479033973117136839209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916135892468547356836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (479033973117136839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2041370104878547356836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (510342526219636839209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21902876522863160791 : Int) * 479033973117136839209 * (2041370104878547356836 : Int) = (21902876522863160791 : Int) * 1916135892468547356836 * (510342526219636839209 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082E0AtanReduced - ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082E0AtanReduced * ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21902876522863160791) (2041370104878547356836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082E0AtanRatio = N3.frac (21902876522863160791) (2041370104878547356836) := rfl
  have hInt35 : (2041370104878547356836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2041370104878547356836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21902876522863160791 : Int) * 2041370104878547356836 = (21902876522863160791 : Int) * 2041370104878547356836 := rfl
  have hBridge38 : ((q11EdgeS004G003082E0AtanReduced - ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082E0AtanReduced * ((q11EdgeS004G003082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082E0AtanDown_exact : rdn q11EdgeS004G003082E0AtanRatio = q11EdgeS004G003082E0AtanDown := by
  have hBridge1 : q11EdgeS004G003082E0AtanRatio = N3.frac (21902876522863160791) (2041370104878547356836) := rfl
  have hInt2 : 0 < (2041370104878547356836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11797207846 : Int) * 2041370104878547356836 ≤ (21902876522863160791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 766967046268608795560 rfl
  have hInt4 : (21902876522863160791 : Int) * 1099511627776 < ((11797207846 : Int)+1) * 2041370104878547356836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274403058609938561275 rfl
  have hBridge5 : (rdn q11EdgeS004G003082E0AtanRatio) = N3.frac (11797207846) 1099511627776 := root129_rdn_cert (11797207846 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11797207846 : Int) * 549755813888 = (5898603923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082E0AtanRatio) = q11EdgeS004G003082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082E0AtanUp_exact : rup q11EdgeS004G003082E0AtanRatio = q11EdgeS004G003082E0AtanUp := by
  have hBridge1 : q11EdgeS004G003082E0AtanRatio = N3.frac (21902876522863160791) (2041370104878547356836) := rfl
  have hInt2 : 0 < (2041370104878547356836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11797207847 : Int)-1) * 2041370104878547356836 < (21902876522863160791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766967046268608795559 rfl
  have hInt4 : (21902876522863160791 : Int) * 1099511627776 ≤ (11797207847 : Int) * 2041370104878547356836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274403058609938561276 rfl
  have hBridge5 : (rup q11EdgeS004G003082E0AtanRatio) = N3.frac (11797207847) 1099511627776 := root129_rup_cert (11797207847 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082E0AtanUp = N3.frac (11797207847) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11797207847 : Int) * 1099511627776 = (11797207847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082E0AtanRatio) = q11EdgeS004G003082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082E0AtanH0 : Rat := ((8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G003082E0AtanH1 : Rat := ((9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G003082E0AtanH2 : Rat := ((19130067817574960833088227898926805698832714014684505168066371472172718237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G003082E0AtanH3 : Rat := ((9042231748455184128914947182555927315141486933295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G003082E0AtanH4 : Rat := ((3324232862186066351532623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G003082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082E0AtanP1 : Rat := ((34793528240430989929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G003082E0AtanP2 : Rat := ((1210589607417668818131819942238899425041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G003082E0AtanP3 : Rat := ((42120683693258925427585980160156462961230124022076561412089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G003082E0AtanP4 : Rat := ((1465527197587665509971155997779135193090695587901374923838548870528920377851681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G003082E0AtanP5 : Rat := ((50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G003082E0AtanP6 : Rat := ((1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G003082E0AtanH6_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 6 0 = q11EdgeS004G003082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082E0AtanH5_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 5 1 = q11EdgeS004G003082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-34793528240430989929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH6)) = q11EdgeS004G003082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E0AtanDown ^ 2) 5 0 q11EdgeS004G003082E0AtanH6 q11EdgeS004G003082E0AtanH5 q11EdgeS004G003082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_20a001c58764008b : q11EdgeS004G003082E0AtanH4 = N3.frac (3324232862186066351532623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanH4_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 4 2 = q11EdgeS004G003082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH4 = N3.frac (3324232862186066351532623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_20a001c58764008b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34793528240430989929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-34793528240430989929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH5) = N3.frac (-34793528240430989929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-34793528240430989929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324232862186066351532623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH5)) = N3.frac (3324232862186066351532623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324232862186066351532623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324232862186066351532623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH5)) = q11EdgeS004G003082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E0AtanDown ^ 2) 4 1 q11EdgeS004G003082E0AtanH5 q11EdgeS004G003082E0AtanH4 q11EdgeS004G003082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a208c2d617f18df : q11EdgeS004G003082E0AtanH3 = N3.frac (9042231748455184128914947182555927315141486933295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanH3_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 3 3 = q11EdgeS004G003082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH3 = N3.frac (9042231748455184128914947182555927315141486933295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a208c2d617f18df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E0AtanH4 = N3.frac (3324232862186066351532623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_20a001c58764008b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-34793528240430989929 : Int) * (3324232862186066351532623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-115661789968239638621817125153409854227953767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH4) = N3.frac (-115661789968239638621817125153409854227953767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-115661789968239638621817125153409854227953767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042231748455184128914947182555927315141486933295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH4)) = N3.frac (9042231748455184128914947182555927315141486933295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042231748455184128914947182555927315141486933295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042231748455184128914947182555927315141486933295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH4)) = q11EdgeS004G003082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E0AtanDown ^ 2) 3 2 q11EdgeS004G003082E0AtanH4 q11EdgeS004G003082E0AtanH3 q11EdgeS004G003082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0f72340c2b3bb0e : q11EdgeS004G003082E0AtanH2 = N3.frac (19130067817574960833088227898926805698832714014684505168066371472172718237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanH2_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 2 4 = q11EdgeS004G003082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH2 = N3.frac (19130067817574960833088227898926805698832714014684505168066371472172718237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e0f72340c2b3bb0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E0AtanH3 = N3.frac (9042231748455184128914947182555927315141486933295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a208c2d617f18df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-34793528240430989929 : Int) * (9042231748455184128914947182555927315141486933295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-314611145696397136183070261021771072352011234361272568829135239786055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH3) = N3.frac (-314611145696397136183070261021771072352011234361272568829135239786055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-314611145696397136183070261021771072352011234361272568829135239786055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130067817574960833088227898926805698832714014684505168066371472172718237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH3)) = N3.frac (19130067817574960833088227898926805698832714014684505168066371472172718237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130067817574960833088227898926805698832714014684505168066371472172718237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130067817574960833088227898926805698832714014684505168066371472172718237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH3)) = q11EdgeS004G003082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E0AtanDown ^ 2) 2 3 q11EdgeS004G003082E0AtanH3 q11EdgeS004G003082E0AtanH2 q11EdgeS004G003082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_142d0c533a668866 : q11EdgeS004G003082E0AtanH1 = N3.frac (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanH1_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 1 5 = q11EdgeS004G003082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH1 = N3.frac (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_142d0c533a668866
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E0AtanH2 = N3.frac (19130067817574960833088227898926805698832714014684505168066371472172718237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e0f72340c2b3bb0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34793528240430989929 : Int) * (19130067817574960833088227898926805698832714014684505168066371472172718237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-665602554852154434633411001134496155968223253270105812051609421851156904644701858188701635173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH2) = N3.frac (-665602554852154434633411001134496155968223253270105812051609421851156904644701858188701635173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-665602554852154434633411001134496155968223253270105812051609421851156904644701858188701635173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH2)) = N3.frac (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH2)) = q11EdgeS004G003082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E0AtanDown ^ 2) 1 4 q11EdgeS004G003082E0AtanH2 q11EdgeS004G003082E0AtanH1 q11EdgeS004G003082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d00653d8d3a69410 : q11EdgeS004G003082E0AtanH0 = N3.frac (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanH0_exact : hsum (-q11EdgeS004G003082E0AtanDown ^ 2) 0 6 = q11EdgeS004G003082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge8 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (-34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082E0AtanH0 = N3.frac (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d00653d8d3a69410
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082E0AtanH1 = N3.frac (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_142d0c533a668866
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34793528240430989929 : Int) * (9636307157166441381371030927381024458399202570973034383597452519619804246519729654690722276535707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-335281125206337847920526930901884826275492111733903611873909242583352037940567945996848530775616559783788522725894803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH1) = N3.frac (-335281125206337847920526930901884826275492111733903611873909242583352037940567945996848530775616559783788522725894803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-335281125206337847920526930901884826275492111733903611873909242583352037940567945996848530775616559783788522725894803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH1)) = N3.frac (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082E0AtanDown ^ 2)) * q11EdgeS004G003082E0AtanH1)) = q11EdgeS004G003082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082E0AtanDown ^ 2) 0 5 q11EdgeS004G003082E0AtanH1 q11EdgeS004G003082E0AtanH0 q11EdgeS004G003082E0AtanH1_exact hBridge33
theorem q11EdgeS004G003082E0AtanP0_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03d94317dad1631a : q11EdgeS004G003082E0AtanP1 = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanP1_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP1 = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_03d94317dad1631a
  have hBridge2 : q11EdgeS004G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge10 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34793528240430989929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0AtanP0 * (q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34793528240430989929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (34793528240430989929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E0AtanP0 * (q11EdgeS004G003082E0AtanDown ^ 2)) = q11EdgeS004G003082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0AtanDown ^ 2) 0 q11EdgeS004G003082E0AtanP0 q11EdgeS004G003082E0AtanP1 q11EdgeS004G003082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_46a19b5db94c5205 : q11EdgeS004G003082E0AtanP2 = N3.frac (1210589607417668818131819942238899425041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanP2_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP2 = N3.frac (1210589607417668818131819942238899425041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46a19b5db94c5205
  have hBridge2 : q11EdgeS004G003082E0AtanP1 = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_03d94317dad1631a
  have hBridge3 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge10 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34793528240430989929 : Int) * (34793528240430989929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1210589607417668818131819942238899425041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0AtanP1 * (q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (1210589607417668818131819942238899425041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1210589607417668818131819942238899425041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1210589607417668818131819942238899425041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E0AtanP1 * (q11EdgeS004G003082E0AtanDown ^ 2)) = q11EdgeS004G003082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0AtanDown ^ 2) 1 q11EdgeS004G003082E0AtanP1 q11EdgeS004G003082E0AtanP2 q11EdgeS004G003082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78899b35dee6f9e7 : q11EdgeS004G003082E0AtanP3 = N3.frac (42120683693258925427585980160156462961230124022076561412089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanP3_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP3 = N3.frac (42120683693258925427585980160156462961230124022076561412089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78899b35dee6f9e7
  have hBridge2 : q11EdgeS004G003082E0AtanP2 = N3.frac (1210589607417668818131819942238899425041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46a19b5db94c5205
  have hBridge3 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge10 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1210589607417668818131819942238899425041 : Int) * (34793528240430989929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42120683693258925427585980160156462961230124022076561412089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0AtanP2 * (q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (42120683693258925427585980160156462961230124022076561412089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42120683693258925427585980160156462961230124022076561412089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42120683693258925427585980160156462961230124022076561412089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E0AtanP2 * (q11EdgeS004G003082E0AtanDown ^ 2)) = q11EdgeS004G003082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0AtanDown ^ 2) 2 q11EdgeS004G003082E0AtanP2 q11EdgeS004G003082E0AtanP3 q11EdgeS004G003082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0fbdfa602a4bd51e : q11EdgeS004G003082E0AtanP4 = N3.frac (1465527197587665509971155997779135193090695587901374923838548870528920377851681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanP4_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP4 = N3.frac (1465527197587665509971155997779135193090695587901374923838548870528920377851681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fbdfa602a4bd51e
  have hBridge2 : q11EdgeS004G003082E0AtanP3 = N3.frac (42120683693258925427585980160156462961230124022076561412089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78899b35dee6f9e7
  have hBridge3 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge10 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42120683693258925427585980160156462961230124022076561412089 : Int) * (34793528240430989929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1465527197587665509971155997779135193090695587901374923838548870528920377851681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0AtanP3 * (q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (1465527197587665509971155997779135193090695587901374923838548870528920377851681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465527197587665509971155997779135193090695587901374923838548870528920377851681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1465527197587665509971155997779135193090695587901374923838548870528920377851681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E0AtanP3 * (q11EdgeS004G003082E0AtanDown ^ 2)) = q11EdgeS004G003082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0AtanDown ^ 2) 3 q11EdgeS004G003082E0AtanP3 q11EdgeS004G003082E0AtanP4 q11EdgeS004G003082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b18faac4725aeb64 : q11EdgeS004G003082E0AtanP5 = N3.frac (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanP5_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP5 = N3.frac (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b18faac4725aeb64
  have hBridge2 : q11EdgeS004G003082E0AtanP4 = N3.frac (1465527197587665509971155997779135193090695587901374923838548870528920377851681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fbdfa602a4bd51e
  have hBridge3 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge10 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1465527197587665509971155997779135193090695587901374923838548870528920377851681 : Int) * (34793528240430989929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0AtanP4 * (q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E0AtanP4 * (q11EdgeS004G003082E0AtanDown ^ 2)) = q11EdgeS004G003082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0AtanDown ^ 2) 4 q11EdgeS004G003082E0AtanP4 q11EdgeS004G003082E0AtanP5 q11EdgeS004G003082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8d4cad0db522724d : q11EdgeS004G003082E0AtanP6 = N3.frac (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanP6_exact : (q11EdgeS004G003082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G003082E0AtanP6 = N3.frac (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d4cad0db522724d
  have hBridge2 : q11EdgeS004G003082E0AtanP5 = N3.frac (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b18faac4725aeb64
  have hBridge3 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5898603923 : Int) * (5898603923 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (34793528240430989929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082E0AtanDown ^ 2) = (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanDown) := pow_two q11EdgeS004G003082E0AtanDown
  have hBridge10 : (q11EdgeS004G003082E0AtanDown ^ 2) = N3.frac (34793528240430989929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50990861936386127259691294723591934939109723453441450929394626164795651488666222991068389166720649 : Int) * (34793528240430989929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082E0AtanP5 * (q11EdgeS004G003082E0AtanDown ^ 2)) = N3.frac (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082E0AtanP5 * (q11EdgeS004G003082E0AtanDown ^ 2)) = q11EdgeS004G003082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082E0AtanDown ^ 2) 5 q11EdgeS004G003082E0AtanP5 q11EdgeS004G003082E0AtanP6 q11EdgeS004G003082E0AtanP5_exact hBridge19
def q11EdgeS004G003082E0AtanSeries : QI := ⟨((202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197 : Rat) / (45045 * 2 ^ 507)), ((202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G003082E0AtanShifted : QI := ⟨((460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G003082E0AtanPositive : QI := ⟨((2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G003082E0AtanValue : QI := ⟨((722977591171 : Rat) / 549755813888), ((180744397793 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_95a89f3d032aec25 : q11EdgeS004G003082E0AtanSeries.lo = N3.frac (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7184cf648a5e9bb0 : q11EdgeS004G003082E0AtanSeries.hi = N3.frac (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanSeries_exact : atser q11EdgeS004G003082E0AtanRatio = q11EdgeS004G003082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082E0AtanRatio q11EdgeS004G003082E0AtanDown q11EdgeS004G003082E0AtanUp q11EdgeS004G003082E0AtanH0 q11EdgeS004G003082E0AtanP6 q11EdgeS004G003082E0AtanSeries
    q11EdgeS004G003082E0AtanDown_exact q11EdgeS004G003082E0AtanUp_exact q11EdgeS004G003082E0AtanH0_exact q11EdgeS004G003082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E0AtanDown = N3.frac (5898603923) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082E0AtanUp = N3.frac (11797207847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082E0AtanH0 = N3.frac (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d00653d8d3a69410
  have hBridge7 : q11EdgeS004G003082E0AtanP6 = N3.frac (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d4cad0db522724d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5898603923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5898603923 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5898603923 : Int) * (8737453612987233372267079405676945912588207488506683549472339636082947908009280857241230836152503275945494034607713621357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (51538778158597018518571113986078541630651615775243500996637107157387268883588187184931927167477726049762442646710157332996936783511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanH0) = N3.frac (51538778158597018518571113986078541630651615775243500996637107157387268883588187184931927167477726049762442646710157332996936783511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5898603923 : Int) * (1774151994787568350319914736151698298214995806100284967132874537310777167843853089708484265995223701853737061675343921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) = N3.frac (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) / (13 : Rat)) = N3.frac (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((51538778158597018518571113986078541630651615775243500996637107157387268883588187184931927167477726049762442646710157332996936783511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanH0) - ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) / (13 : Rat))) = N3.frac (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((51538778158597018518571113986078541630651615775243500996637107157387268883588187184931927167477726049762442646710157332996936783511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10465019916452226222827687367689917504963398159291688238547899808048160072422581286390136217783202027017035804208676604784802083 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (202496318788784959862641043750258461705642211166771631163499889286710099891822007617132692364495390136100738301744161595416962253682873397058275214165875387 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanH0) + ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) / (13 : Rat))) = N3.frac (202496318788784959862641043750258461705642211166771631163499889286710099891822007617132692364495390136100738301744161595416962253682873397058275214165875387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11797207847 : Int) * 549755813888 - (5898603923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G003082E0AtanUp - q11EdgeS004G003082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((202496318788784959862641043750258461705642211166771631163499889286710099891822007617132692364495390136100738301744161595416962253682873397058275214165875387 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanH0) + ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G003082E0AtanUp - q11EdgeS004G003082E0AtanDown)) = N3.frac (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082E0AtanSeries.lo = N3.frac (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95a89f3d032aec25
  have hBridge52 : q11EdgeS004G003082E0AtanSeries.hi = N3.frac (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7184cf648a5e9bb0
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanH0) - ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) / (13 : Rat))) = q11EdgeS004G003082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanH0) + ((q11EdgeS004G003082E0AtanDown * q11EdgeS004G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G003082E0AtanUp - q11EdgeS004G003082E0AtanDown)) = q11EdgeS004G003082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_536ba847589dce02 : q11EdgeS004G003082E0AtanShifted.lo = N3.frac (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29844fa67b3a4b91 : q11EdgeS004G003082E0AtanShifted.hi = N3.frac (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanShifted_exact : atanS q11EdgeS004G003082E0AtanReduced = q11EdgeS004G003082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082E0AtanReduced q11EdgeS004G003082E0AtanRatio q11EdgeS004G003082E0AtanIndex q11EdgeS004G003082E0AtanSeries q11EdgeS004G003082E0AtanShifted
    q11EdgeS004G003082E0AtanIndex_exact q11EdgeS004G003082E0AtanRatio_exact q11EdgeS004G003082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082E0AtanSeries.lo = N3.frac (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95a89f3d032aec25
  have hBridge9 : q11EdgeS004G003082E0AtanSeries.hi = N3.frac (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7184cf648a5e9bb0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (202496318788784959862640971227670440691714486970898173072371579890360856000422514480187022590746088247612423618100172357826915025624750230929404055487440197 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082E0AtanSeries.lo) = N3.frac (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (202496318805950385088347082576257490906818136001054541727018398257712385688492523971519452906282400440360381348728341784914491712706976676412955489022057147 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082E0AtanSeries.hi) = N3.frac (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082E0AtanShifted.lo = N3.frac (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_536ba847589dce02
  have hBridge21 : q11EdgeS004G003082E0AtanShifted.hi = N3.frac (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29844fa67b3a4b91
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082E0AtanSeries.lo) = q11EdgeS004G003082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082E0AtanSeries.hi) = q11EdgeS004G003082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e1204e6bf27a684e : q11EdgeS004G003082E0AtanPositive.lo = N3.frac (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ae49797e5d773e8 : q11EdgeS004G003082E0AtanPositive.hi = N3.frac (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082E0AtanPositive_exact : atanP q11EdgeS004G003082E0AtanMagnitude = q11EdgeS004G003082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082E0AtanMagnitude q11EdgeS004G003082E0AtanReduced q11EdgeS004G003082E0AtanShifted q11EdgeS004G003082E0AtanPositive
    q11EdgeS004G003082E0AtanReduced_exact q11EdgeS004G003082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E0AtanMagnitude = N3.frac (479033973117136839209) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (479033973117136839209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353799760707136839208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082E0AtanShifted.lo = N3.frac (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_536ba847589dce02
  have hBridge24 : q11EdgeS004G003082E0AtanShifted.hi = N3.frac (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29844fa67b3a4b91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (460254845639605555854185361787220411789581387348714624743942774300006236920577190716424278567828207031742449756602950082978178494838750461623868723528156008436823482724299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082E0AtanShifted.hi) = N3.frac (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (460254845637968533333790723667393754674408224289201745865309649905194792431165610290364521419900661015442678975497319233773526709671736534590657929867169558460634920095797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082E0AtanShifted.lo) = N3.frac (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082E0AtanPositive.lo = N3.frac (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1204e6bf27a684e
  have hBridge46 : q11EdgeS004G003082E0AtanPositive.hi = N3.frac (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ae49797e5d773e8
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082E0AtanShifted.hi) = q11EdgeS004G003082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082E0AtanShifted.lo) = q11EdgeS004G003082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082E0AtanValue_exact : atanI q11EdgeS004G003082E0AtanArgument = q11EdgeS004G003082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082E0AtanArgument q11EdgeS004G003082E0AtanMagnitude q11EdgeS004G003082E0AtanPositive q11EdgeS004G003082E0AtanValue
    q11EdgeS004G003082E0AtanMagnitude_exact q11EdgeS004G003082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E0AtanArgument = N3.frac (479033973117136839209) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (479033973117136839209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479033973117136839209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082E0AtanPositive.lo = N3.frac (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1204e6bf27a684e
  have hBridge10 : q11EdgeS004G003082E0AtanPositive.hi = N3.frac (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ae49797e5d773e8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1445955182342 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182854947843265323590350292062935128769772208389414555316738777573511787659696516385257388658119223349942807564413166638053474679888891819856959806813351962030907857043456 rfl
  have hInt13 : (2367061191770123073292905535169004985784812266695710003904468154248897224283610022736774689657255698179033529979463101480770505032960577591001103441830113540328425508016181 : Int) * 1099511627776 < ((1445955182342 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1617070344303728213210725512302289527133531514315783850961030505579446548022048665801228223021816723413505565073842978364512337345372430568902604710562648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G003082E0AtanPositive.lo) = N3.frac (1445955182342) 1099511627776 := root129_rdn_cert (1445955182342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1445955182344 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182854961696544443041008458921878384370029742266907117329361862884900851268063892040556462040630844930676648660998895987871565597204377963333028265832742237953751030693887 rfl
  have hInt17 : (2367061191771760095822299799749566610583990808777049006062617797257234660804410449578599238483591970106265728818968412063792398681318872243047143295617406602248411893231563 : Int) * 1099511627776 ≤ (1445955182344 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1617070330450449093760067345443346271533273980438291288948407420268057484413681290145929149639305101832771723977257249014694246428056944425426536251543257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G003082E0AtanPositive.hi) = N3.frac (1445955182344) 1099511627776 := root129_rup_cert (1445955182344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082E0AtanValue.lo = N3.frac (722977591171) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082E0AtanValue.hi = N3.frac (180744397793) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1445955182342 : Int) * 549755813888 = (722977591171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082E0AtanPositive.lo) = q11EdgeS004G003082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1445955182344 : Int) * 137438953472 = (180744397793 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082E0AtanPositive.hi) = q11EdgeS004G003082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082E0 : EV := ⟨⟨((218334960697 : Rat) / 549755813888), ((436669921439 : Rat) / 1099511627776)⟩, ⟨((458719162131 : Rat) / 549755813888), ((1834876648563 : Rat) / 2199023255552)⟩, ⟨((722977591171 : Rat) / 549755813888), ((180744397793 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G003082E0AtU_exact : edge q11EdgeS004G003082E0U q11EdgeS004G003082Y = q11EdgeS004G003082E0 := by
  refine q11Edge082_exact q11EdgeS004G003082E0U q11EdgeS004G003082Y q11EdgeS004G003082E0LogArgument q11EdgeS004G003082E0AtanArgument q11EdgeS004G003082E0LogValue q11EdgeS004G003082E0AtanValue q11EdgeS004G003082E0
    q11EdgeS004G003082E0LogArgument_exact q11EdgeS004G003082E0AtanArgument_exact q11EdgeS004G003082E0LogValue_exact q11EdgeS004G003082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082E0U = N3.frac (479033973117136839209) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (479033973117136839209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479033973117136839209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082E0LogValue.lo = N3.frac (458719162131) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G003082E0LogValue.hi = N3.frac (1834876648563) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (458719162131 : Int) * (549755813888 : Int) = (458719162131 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) = N3.frac (458719162131) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1834876648563 : Int) * (2199023255552 : Int) = (1834876648563 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) = N3.frac (1834876648563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082E0AtanValue.lo = N3.frac (722977591171) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082E0AtanValue.hi = N3.frac (180744397793) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((458719162131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-91036651757 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) - (1 : Rat)) = N3.frac (-91036651757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (479033973117136839209 : Int) * (-91036651757 : Int) * (118171977271626395475289047040000 : Int) = (-43609648990436886199985436340213 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) - (1 : Rat))) = N3.frac (-43609648990436886199985436340213) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (722977591171 : Int) * (184643714486916242930139136 : Int) = (141471139406842429112671875 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.lo) = N3.frac (141471139406842429112671875) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-43609648990436886199985436340213 : Int) * 184643714486916242930139136 + (141471139406842429112671875 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (46931880229942268432124563659787 : Int) * 118171977271626395475289047040000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.lo)) = N3.frac (46931880229942268432124563659787) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1834876648563 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-364146606989 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) - (1 : Rat)) = N3.frac (-364146606989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (479033973117136839209 : Int) * (-364146606989 : Int) * (472687909086505581901156188160000 : Int) = (-174438595943065219848373408631701 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) - (1 : Rat))) = N3.frac (-174438595943065219848373408631701) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (46160928621729060732534784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (180744397793 : Int) * (46160928621729060732534784 : Int) = (35367784851759526892390625 : Int) * 42990714890630041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.hi) = N3.frac (35367784851759526892390625) (46160928621729060732534784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (46160928621729060732534784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-174438595943065219848373408631701 : Int) * 46160928621729060732534784 + (35367784851759526892390625 : Int) * 472687909086505581901156188160000) * (472687909086505581901156188160000 : Int) = (187727520938952335529706591368299 : Int) * 472687909086505581901156188160000 * 46160928621729060732534784 := rfl
  have hBridge77 : ((q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.hi)) = N3.frac (187727520938952335529706591368299) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (436669921394 : Int) * 118171977271626395475289047040000 ≤ (46931880229942268432124563659787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37444039581192919180171869683712 rfl
  have hInt80 : (46931880229942268432124563659787 : Int) * 1099511627776 < ((436669921394 : Int)+1) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80727937690433476295117177356287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.lo))) = N3.frac (436669921394) 1099511627776 := root129_rdn_cert (436669921394 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (472687909086505581901156188160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((436669921439 : Int)-1) * 472687909086505581901156188160000 < (187727520938952335529706591368299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443727567618266113840158840193023 rfl
  have hInt84 : (187727520938952335529706591368299 : Int) * 1099511627776 ≤ (436669921439 : Int) * 472687909086505581901156188160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28960341468239468060997347966976 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.hi))) = N3.frac (436669921439) 1099511627776 := root129_rup_cert (436669921439 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082E0.g.lo = N3.frac (218334960697) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (436669921394 : Int) * 549755813888 = (218334960697 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.lo))) = q11EdgeS004G003082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082E0.g.hi = N3.frac (436669921439) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (436669921439 : Int) * 1099511627776 = (436669921439 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082E0AtanValue.hi))) = q11EdgeS004G003082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082E0.l.lo = N3.frac (458719162131) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (458719162131 : Int) * 549755813888 = (458719162131 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.lo) = q11EdgeS004G003082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082E0.l.hi = N3.frac (1834876648563) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1834876648563 : Int) * 2199023255552 = (1834876648563 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082E0LogValue.hi) = q11EdgeS004G003082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082E0.a.lo = N3.frac (722977591171) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (722977591171 : Int) * 549755813888 = (722977591171 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082E0AtanValue.lo = q11EdgeS004G003082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082E0.a.hi = N3.frac (180744397793) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (180744397793 : Int) * 137438953472 = (180744397793 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G003082E0AtanValue.hi = q11EdgeS004G003082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082E0_exact : edge (q11EdgeS004G003082X) q11EdgeS004G003082Y = q11EdgeS004G003082E0 := by
  rw [q11EdgeS004G003082E0U_exact]
  exact q11EdgeS004G003082E0AtU_exact

end Li2Lean.P0.Q11Data
end
