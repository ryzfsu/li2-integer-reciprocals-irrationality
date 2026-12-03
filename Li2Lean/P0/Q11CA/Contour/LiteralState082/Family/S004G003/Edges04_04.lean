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
def q11EdgeS004G003082P04U : Rat := ((317818792277274185459 : Rat) / 214953574453150205000)
def q11EdgeS004G003082P04LogArgument : Rat := ((116692392682538155435707664977951927040681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082P04AtanArgument : Rat := ((317818792277274185459 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082P04U_exact : q11EdgeS004G003082X - pinnedEdge 4 = q11EdgeS004G003082P04U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (24 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (317818792277274185459 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 4) = N3.frac (317818792277274185459) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P04U = N3.frac (317818792277274185459) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317818792277274185459 : Int) * 214953574453150205000 = (317818792277274185459 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 4) = q11EdgeS004G003082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P04LogArgument_exact : q11EdgeS004G003082P04U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P04LogArgument := by
  have hBridge1 : q11EdgeS004G003082P04U = N3.frac (317818792277274185459) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317818792277274185459 : Int) * (317818792277274185459 : Int) * (46205039170185988452510448291542025000000 : Int) = (101008784724585157427607664977951927040681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082P04U * q11EdgeS004G003082P04U) = N3.frac (101008784724585157427607664977951927040681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04U ^ 2) = (q11EdgeS004G003082P04U * q11EdgeS004G003082P04U) := pow_two q11EdgeS004G003082P04U
  have hBridge8 : (q11EdgeS004G003082P04U ^ 2) = N3.frac (101008784724585157427607664977951927040681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((101008784724585157427607664977951927040681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (116692392682538155435707664977951927040681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P04U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (116692392682538155435707664977951927040681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P04LogArgument = N3.frac (116692392682538155435707664977951927040681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116692392682538155435707664977951927040681 : Int) * 46205039170185988452510448291542025000000 = (116692392682538155435707664977951927040681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P04U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P04AtanArgument_exact : q11EdgeS004G003082P04U / q11EdgeS004G003082Y = q11EdgeS004G003082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P04U = N3.frac (317818792277274185459) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317818792277274185459 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (317818792277274185459 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P04U / q11EdgeS004G003082Y) = N3.frac (317818792277274185459) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P04AtanArgument = N3.frac (317818792277274185459) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317818792277274185459 : Int) * 125234212410000000000 = (317818792277274185459 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P04U / q11EdgeS004G003082Y) = q11EdgeS004G003082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P04LogK : Int := 1
def q11EdgeS004G003082P04LogDown : Rat := ((694213471797 : Rat) / 549755813888)
def q11EdgeS004G003082P04LogUp : Rat := ((1388426943595 : Rat) / 1099511627776)
def q11EdgeS004G003082P04LogY : Rat := ((144457657909 : Rat) / 1243969285685)
theorem q11EdgeS004G003082P04LogK_exact : logRed q11EdgeS004G003082P04LogArgument = q11EdgeS004G003082P04LogK := by
  have hBridge1 : q11EdgeS004G003082P04LogArgument = N3.frac (116692392682538155435707664977951927040681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22771259183104688939373565751049626349721 : Int) * 116692392682538155435707664977951927040681 + (-57509586966983827782601438907374091099196 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P04LogArgument.num = (116692392682538155435707664977951927040681 : Int) ∧ q11EdgeS004G003082P04LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (22771259183104688939373565751049626349721) (-57509586966983827782601438907374091099196) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 116692392682538155435707664977951927040681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116692392682538155435707664977951927040681 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116692392682538155435707664977951927040681 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116692392682538155435707664977951927040681 : Int) * 1 * (92410078340371976905020896583084050000000 : Int) = (116692392682538155435707664977951927040681 : Int) * 46205039170185988452510448291542025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P04LogArgument / pow2z (1 : Int)) = N3.frac (116692392682538155435707664977951927040681) (92410078340371976905020896583084050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (92410078340371976905020896583084050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92410078340371976905020896583084049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116692392682538155435707664977951927040681 : Int) * 3 ≤ (4 : Int) * 92410078340371976905020896583084050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19563135313873441312960591398480418877957 rfl
  have hBridge42 : (q11EdgeS004G003082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (92410078340371976905020896583084050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92410078340371976905020896583084049999999 rfl
  have hInt45 : (2 : Int) * 92410078340371976905020896583084050000000 ≤ (116692392682538155435707664977951927040681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165257021366870512497081201767687681122043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116692392682538155435707664977951927040681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G003082P04LogDown_exact : rdn (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK) = q11EdgeS004G003082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogArgument = N3.frac (116692392682538155435707664977951927040681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92410078340371976905020896583084050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116692392682538155435707664977951927040681 : Int) * 1 * (92410078340371976905020896583084050000000 : Int) = (116692392682538155435707664977951927040681 : Int) * 46205039170185988452510448291542025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK) = N3.frac (116692392682538155435707664977951927040681) (92410078340371976905020896583084050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (92410078340371976905020896583084050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1388426943594 : Int) * 92410078340371976905020896583084050000000 ≤ (116692392682538155435707664977951927040681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48954583057718158835044827264081181555456 rfl
  have hInt18 : (116692392682538155435707664977951927040681 : Int) * 1099511627776 < ((1388426943594 : Int)+1) * 92410078340371976905020896583084050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43455495282653818069976069319002868444543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK)) = N3.frac (1388426943594) 1099511627776 := root129_rdn_cert (1388426943594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P04LogDown = N3.frac (694213471797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388426943594 : Int) * 549755813888 = (694213471797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK)) = q11EdgeS004G003082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P04LogUp_exact : rup (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK) = q11EdgeS004G003082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogArgument = N3.frac (116692392682538155435707664977951927040681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92410078340371976905020896583084050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116692392682538155435707664977951927040681 : Int) * 1 * (92410078340371976905020896583084050000000 : Int) = (116692392682538155435707664977951927040681 : Int) * 46205039170185988452510448291542025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK) = N3.frac (116692392682538155435707664977951927040681) (92410078340371976905020896583084050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (92410078340371976905020896583084050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1388426943595 : Int)-1) * 92410078340371976905020896583084050000000 < (116692392682538155435707664977951927040681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48954583057718158835044827264081181555455 rfl
  have hInt18 : (116692392682538155435707664977951927040681 : Int) * 1099511627776 ≤ (1388426943595 : Int) * 92410078340371976905020896583084050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43455495282653818069976069319002868444544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK)) = N3.frac (1388426943595) 1099511627776 := root129_rup_cert (1388426943595 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P04LogUp = N3.frac (1388426943595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388426943595 : Int) * 1099511627776 = (1388426943595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P04LogArgument / pow2z q11EdgeS004G003082P04LogK)) = q11EdgeS004G003082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P04LogY_exact : logCoordinate q11EdgeS004G003082P04LogDown = q11EdgeS004G003082P04LogY := by
  have hBridge1 : q11EdgeS004G003082P04LogDown = N3.frac (694213471797) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((694213471797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (144457657909 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P04LogDown - (1 : Rat)) = N3.frac (144457657909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((694213471797 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1243969285685 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P04LogDown + (1 : Rat)) = N3.frac (1243969285685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144457657909 : Int) * 549755813888 * (1243969285685 : Int) = (144457657909 : Int) * 549755813888 * (1243969285685 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P04LogDown - (1 : Rat)) / (q11EdgeS004G003082P04LogDown + (1 : Rat))) = N3.frac (144457657909) (1243969285685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P04LogDown = ((q11EdgeS004G003082P04LogDown - (1 : Rat)) / (q11EdgeS004G003082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P04LogDown = N3.frac (144457657909) (1243969285685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt23 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144457657909 : Int) * 1243969285685 = (144457657909 : Int) * 1243969285685 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P04LogDown = q11EdgeS004G003082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P04LogH0 : Rat := ((882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084 : Rat) / 878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875)
def q11EdgeS004G003082P04LogH1 : Rat := ((190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289 : Rat) / 567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875)
def q11EdgeS004G003082P04LogH2 : Rat := ((74085009850756418750445696454615406639396555506914836619776715456838221344 : Rat) / 366853899366494126425220462781904156687195661046043890986465902489317046875)
def q11EdgeS004G003082P04LogH3 : Rat := ((34226062225032902894561544790141700645738797274249 : Rat) / 237068485163784368558482928572409432050552235461875)
def q11EdgeS004G003082P04LogH4 : Rat := ((17209867555361123637382004 : Rat) / 153198498789037265446003275)
def q11EdgeS004G003082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P04LogP1 : Rat := ((20868014928553670252281 : Rat) / 1547459583727649145919225)
def q11EdgeS004G003082P04LogP2 : Rat := ((435474047058338843363885418849796906185702961 : Rat) / 2394631163270549177358413419923327596470224600625)
def q11EdgeS004G003082P04LogP3 : Rat := ((9087478915011098495696433189969158610590409336215253255852198704041 : Rat) / 3705594943095900266921418815978829865527228899454988797843089924134515625)
def q11EdgeS004G003082P04LogP4 : Rat := ((189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521 : Rat) / 5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625)
def q11EdgeS004G003082P04LogP5 : Rat := ((3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401 : Rat) / 8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625)
def q11EdgeS004G003082P04LogP6 : Rat := ((82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681 : Rat) / 13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625)
theorem q11EdgeS004G003082P04LogH6_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 6 0 = q11EdgeS004G003082P04LogH6 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P04LogH5_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 5 1 = q11EdgeS004G003082P04LogH5 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20868014928553670252281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1547459583727649145919225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH6)) = q11EdgeS004G003082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 5 0 q11EdgeS004G003082P04LogH6 q11EdgeS004G003082P04LogH5 q11EdgeS004G003082P04LogH6_exact hBridge32
theorem q11EdgeS004G003082P04LogH4_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 4 2 = q11EdgeS004G003082P04LogH4 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH4 = N3.frac (17209867555361123637382004) (153198498789037265446003275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17022055421004140605111475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20868014928553670252281 : Int) * (1 : Int) * (17022055421004140605111475 : Int) = (20868014928553670252281 : Int) * 1547459583727649145919225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH5) = N3.frac (20868014928553670252281) (17022055421004140605111475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17022055421004140605111475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153198498789037265446003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17022055421004140605111475 + (20868014928553670252281 : Int) * 9) * (153198498789037265446003275 : Int) = (17209867555361123637382004 : Int) * 9 * 17022055421004140605111475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH5)) = N3.frac (17209867555361123637382004) (153198498789037265446003275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153198498789037265446003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153198498789037265446003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17209867555361123637382004 : Int) * 153198498789037265446003275 = (17209867555361123637382004 : Int) * 153198498789037265446003275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH5)) = q11EdgeS004G003082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 4 1 q11EdgeS004G003082P04LogH5 q11EdgeS004G003082P04LogH4 q11EdgeS004G003082P04LogH5_exact hBridge32
theorem q11EdgeS004G003082P04LogH3_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 3 3 = q11EdgeS004G003082P04LogH3 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH3 = N3.frac (34226062225032902894561544790141700645738797274249) (237068485163784368558482928572409432050552235461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P04LogH4 = N3.frac (17209867555361123637382004) (153198498789037265446003275) := rfl
  have hInt19 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153198498789037265446003275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237068485163784368558482928572409432050552235461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20868014928553670252281 : Int) * (17209867555361123637382004 : Int) * (237068485163784368558482928572409432050552235461875 : Int) = (359135773063707386206840708368924638517049351124 : Int) * 1547459583727649145919225 * 153198498789037265446003275 := rfl
  have hBridge23 : ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH4) = N3.frac (359135773063707386206840708368924638517049351124) (237068485163784368558482928572409432050552235461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237068485163784368558482928572409432050552235461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237068485163784368558482928572409432050552235461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237068485163784368558482928572409432050552235461875 + (359135773063707386206840708368924638517049351124 : Int) * 7) * (237068485163784368558482928572409432050552235461875 : Int) = (34226062225032902894561544790141700645738797274249 : Int) * 7 * 237068485163784368558482928572409432050552235461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH4)) = N3.frac (34226062225032902894561544790141700645738797274249) (237068485163784368558482928572409432050552235461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237068485163784368558482928572409432050552235461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237068485163784368558482928572409432050552235461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34226062225032902894561544790141700645738797274249 : Int) * 237068485163784368558482928572409432050552235461875 = (34226062225032902894561544790141700645738797274249 : Int) * 237068485163784368558482928572409432050552235461875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH4)) = q11EdgeS004G003082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 3 2 q11EdgeS004G003082P04LogH4 q11EdgeS004G003082P04LogH3 q11EdgeS004G003082P04LogH4_exact hBridge32
theorem q11EdgeS004G003082P04LogH2_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 2 4 = q11EdgeS004G003082P04LogH2 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH2 = N3.frac (74085009850756418750445696454615406639396555506914836619776715456838221344) (366853899366494126425220462781904156687195661046043890986465902489317046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P04LogH3 = N3.frac (34226062225032902894561544790141700645738797274249) (237068485163784368558482928572409432050552235461875) := rfl
  have hInt19 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237068485163784368558482928572409432050552235461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20868014928553670252281 : Int) * (34226062225032902894561544790141700645738797274249 : Int) * (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) = (714229977457593465401603898234575301957423297706058422483534958974811969 : Int) * 1547459583727649145919225 * 237068485163784368558482928572409432050552235461875 := rfl
  have hBridge23 : ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH3) = N3.frac (714229977457593465401603898234575301957423297706058422483534958974811969) (366853899366494126425220462781904156687195661046043890986465902489317046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 366853899366494126425220462781904156687195661046043890986465902489317046875 + (714229977457593465401603898234575301957423297706058422483534958974811969 : Int) * 5) * (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) = (74085009850756418750445696454615406639396555506914836619776715456838221344 : Int) * 5 * 366853899366494126425220462781904156687195661046043890986465902489317046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH3)) = N3.frac (74085009850756418750445696454615406639396555506914836619776715456838221344) (366853899366494126425220462781904156687195661046043890986465902489317046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74085009850756418750445696454615406639396555506914836619776715456838221344 : Int) * 366853899366494126425220462781904156687195661046043890986465902489317046875 = (74085009850756418750445696454615406639396555506914836619776715456838221344 : Int) * 366853899366494126425220462781904156687195661046043890986465902489317046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH3)) = q11EdgeS004G003082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 2 3 q11EdgeS004G003082P04LogH3 q11EdgeS004G003082P04LogH2 q11EdgeS004G003082P04LogH3_exact hBridge32
theorem q11EdgeS004G003082P04LogH1_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 1 5 = q11EdgeS004G003082P04LogH1 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH1 = N3.frac (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289) (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P04LogH2 = N3.frac (74085009850756418750445696454615406639396555506914836619776715456838221344) (366853899366494126425220462781904156687195661046043890986465902489317046875) := rfl
  have hInt19 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366853899366494126425220462781904156687195661046043890986465902489317046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20868014928553670252281 : Int) * (74085009850756418750445696454615406639396555506914836619776715456838221344 : Int) * (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) = (1546007091547630664670428576796510327786935292690943511087297515611362014008437393410135798885664 : Int) * 1547459583727649145919225 * 366853899366494126425220462781904156687195661046043890986465902489317046875 := rfl
  have hBridge23 : ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH2) = N3.frac (1546007091547630664670428576796510327786935292690943511087297515611362014008437393410135798885664) (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 + (1546007091547630664670428576796510327786935292690943511087297515611362014008437393410135798885664 : Int) * 3) * (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) = (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289 : Int) * 3 * 567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH2)) = N3.frac (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289) (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289 : Int) * 567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 = (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289 : Int) * 567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH2)) = q11EdgeS004G003082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 1 4 q11EdgeS004G003082P04LogH2 q11EdgeS004G003082P04LogH1 q11EdgeS004G003082P04LogH2_exact hBridge32
theorem q11EdgeS004G003082P04LogH0_exact : hsum (q11EdgeS004G003082P04LogY ^ 2) 0 6 = q11EdgeS004G003082P04LogH0 := by
  have hBridge1 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt2 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge6 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge8 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P04LogH0 = N3.frac (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084) (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P04LogH1 = N3.frac (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289) (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875) := rfl
  have hInt19 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20868014928553670252281 : Int) * (190776534559060927865032997378647032259825141981957685839175650363498707188014435104497180561776289 : Int) * (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) = (3981127571196218632367649937535673900017953751582961826658348835268442971438016713002739704280835681607734079236113965209 : Int) * 1547459583727649145919225 * 567691582402539891601087706405551565796114620067800226984265058543662035522017993133261134288671875 := rfl
  have hBridge23 : ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH1) = N3.frac (3981127571196218632367649937535673900017953751582961826658348835268442971438016713002739704280835681607734079236113965209) (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 + (3981127571196218632367649937535673900017953751582961826658348835268442971438016713002739704280835681607734079236113965209 : Int) * 1) * (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) = (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084 : Int) * 1 * 878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH1)) = N3.frac (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084) (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084 : Int) * 878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 = (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084 : Int) * 878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P04LogY ^ 2) * q11EdgeS004G003082P04LogH1)) = q11EdgeS004G003082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 0 5 q11EdgeS004G003082P04LogH1 q11EdgeS004G003082P04LogH0 q11EdgeS004G003082P04LogH1_exact hBridge32
theorem q11EdgeS004G003082P04LogP0_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P04LogP0 := by
  have hBridge1 : q11EdgeS004G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P04LogP1_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P04LogP1 := by
  have hBridge1 : q11EdgeS004G003082P04LogP1 = N3.frac (20868014928553670252281) (1547459583727649145919225) := rfl
  have hBridge2 : q11EdgeS004G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt4 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge8 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge10 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20868014928553670252281 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1 * 1547459583727649145919225 := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogP0 * (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20868014928553670252281 : Int) * 1547459583727649145919225 = (20868014928553670252281 : Int) * 1547459583727649145919225 := rfl
  have hBridge19 : (q11EdgeS004G003082P04LogP0 * (q11EdgeS004G003082P04LogY ^ 2)) = q11EdgeS004G003082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 0 q11EdgeS004G003082P04LogP0 q11EdgeS004G003082P04LogP1 q11EdgeS004G003082P04LogP0_exact hBridge19
theorem q11EdgeS004G003082P04LogP2_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P04LogP2 := by
  have hBridge1 : q11EdgeS004G003082P04LogP2 = N3.frac (435474047058338843363885418849796906185702961) (2394631163270549177358413419923327596470224600625) := rfl
  have hBridge2 : q11EdgeS004G003082P04LogP1 = N3.frac (20868014928553670252281) (1547459583727649145919225) := rfl
  have hBridge3 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt4 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge8 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge10 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge9.trans hBridge8
  have hInt11 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2394631163270549177358413419923327596470224600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20868014928553670252281 : Int) * (20868014928553670252281 : Int) * (2394631163270549177358413419923327596470224600625 : Int) = (435474047058338843363885418849796906185702961 : Int) * 1547459583727649145919225 * 1547459583727649145919225 := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogP1 * (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (435474047058338843363885418849796906185702961) (2394631163270549177358413419923327596470224600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2394631163270549177358413419923327596470224600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2394631163270549177358413419923327596470224600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435474047058338843363885418849796906185702961 : Int) * 2394631163270549177358413419923327596470224600625 = (435474047058338843363885418849796906185702961 : Int) * 2394631163270549177358413419923327596470224600625 := rfl
  have hBridge19 : (q11EdgeS004G003082P04LogP1 * (q11EdgeS004G003082P04LogY ^ 2)) = q11EdgeS004G003082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 1 q11EdgeS004G003082P04LogP1 q11EdgeS004G003082P04LogP2 q11EdgeS004G003082P04LogP1_exact hBridge19
theorem q11EdgeS004G003082P04LogP3_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P04LogP3 := by
  have hBridge1 : q11EdgeS004G003082P04LogP3 = N3.frac (9087478915011098495696433189969158610590409336215253255852198704041) (3705594943095900266921418815978829865527228899454988797843089924134515625) := rfl
  have hBridge2 : q11EdgeS004G003082P04LogP2 = N3.frac (435474047058338843363885418849796906185702961) (2394631163270549177358413419923327596470224600625) := rfl
  have hBridge3 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt4 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge8 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge10 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge9.trans hBridge8
  have hInt11 : (2394631163270549177358413419923327596470224600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3705594943095900266921418815978829865527228899454988797843089924134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435474047058338843363885418849796906185702961 : Int) * (20868014928553670252281 : Int) * (3705594943095900266921418815978829865527228899454988797843089924134515625 : Int) = (9087478915011098495696433189969158610590409336215253255852198704041 : Int) * 2394631163270549177358413419923327596470224600625 * 1547459583727649145919225 := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogP2 * (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (9087478915011098495696433189969158610590409336215253255852198704041) (3705594943095900266921418815978829865527228899454988797843089924134515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3705594943095900266921418815978829865527228899454988797843089924134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3705594943095900266921418815978829865527228899454988797843089924134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9087478915011098495696433189969158610590409336215253255852198704041 : Int) * 3705594943095900266921418815978829865527228899454988797843089924134515625 = (9087478915011098495696433189969158610590409336215253255852198704041 : Int) * 3705594943095900266921418815978829865527228899454988797843089924134515625 := rfl
  have hBridge19 : (q11EdgeS004G003082P04LogP2 * (q11EdgeS004G003082P04LogY ^ 2)) = q11EdgeS004G003082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 2 q11EdgeS004G003082P04LogP2 q11EdgeS004G003082P04LogP3 q11EdgeS004G003082P04LogP2_exact hBridge19
theorem q11EdgeS004G003082P04LogP4_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P04LogP4 := by
  have hBridge1 : q11EdgeS004G003082P04LogP4 = N3.frac (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521) (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625) := rfl
  have hBridge2 : q11EdgeS004G003082P04LogP3 = N3.frac (9087478915011098495696433189969158610590409336215253255852198704041) (3705594943095900266921418815978829865527228899454988797843089924134515625) := rfl
  have hBridge3 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt4 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge8 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge10 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge9.trans hBridge8
  have hInt11 : (3705594943095900266921418815978829865527228899454988797843089924134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9087478915011098495696433189969158610590409336215253255852198704041 : Int) * (20868014928553670252281 : Int) * (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 : Int) = (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521 : Int) * 3705594943095900266921418815978829865527228899454988797843089924134515625 * 1547459583727649145919225 := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogP3 * (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521) (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521 : Int) * 5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 = (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521 : Int) * 5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 := rfl
  have hBridge19 : (q11EdgeS004G003082P04LogP3 * (q11EdgeS004G003082P04LogY ^ 2)) = q11EdgeS004G003082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 3 q11EdgeS004G003082P04LogP3 q11EdgeS004G003082P04LogP4 q11EdgeS004G003082P04LogP3_exact hBridge19
theorem q11EdgeS004G003082P04LogP5_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P04LogP5 := by
  have hBridge1 : q11EdgeS004G003082P04LogP5 = N3.frac (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401) (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625) := rfl
  have hBridge2 : q11EdgeS004G003082P04LogP4 = N3.frac (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521) (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625) := rfl
  have hBridge3 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt4 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge8 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge10 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge9.trans hBridge8
  have hInt11 : (5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189637645661368313437343974626658245502482486568305371339965642937437835420162921724167521 : Int) * (20868014928553670252281 : Int) * (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 : Int) = (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401 : Int) * 5734258408106463551526138448540924907031460808765658858426919783269313490121393870032940750390625 * 1547459583727649145919225 := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogP4 * (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401) (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401 : Int) * 8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 = (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401 : Int) * 8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 := rfl
  have hBridge19 : (q11EdgeS004G003082P04LogP4 * (q11EdgeS004G003082P04LogY ^ 2)) = q11EdgeS004G003082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 4 q11EdgeS004G003082P04LogP4 q11EdgeS004G003082P04LogP5 q11EdgeS004G003082P04LogP4_exact hBridge19
theorem q11EdgeS004G003082P04LogP6_exact : (q11EdgeS004G003082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P04LogP6 := by
  have hBridge1 : q11EdgeS004G003082P04LogP6 = N3.frac (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681) (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625) := rfl
  have hBridge2 : q11EdgeS004G003082P04LogP5 = N3.frac (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401) (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625) := rfl
  have hBridge3 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hInt4 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge8 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge10 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge9.trans hBridge8
  have hInt11 : (8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3957361220677205120831981734376471214618210524341284292735044228714016684163010574968859489105895374846776365401 : Int) * (20868014928553670252281 : Int) * (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 : Int) = (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681 : Int) * 8873533129195200140188140174612728660453263232484027845046912059426019219536513381099463578557732388647801658543447265625 * 1547459583727649145919225 := rfl
  have hBridge15 : (q11EdgeS004G003082P04LogP5 * (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681) (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681 : Int) * 13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 = (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681 : Int) * 13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 := rfl
  have hBridge19 : (q11EdgeS004G003082P04LogP5 * (q11EdgeS004G003082P04LogY ^ 2)) = q11EdgeS004G003082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04LogY ^ 2) 5 q11EdgeS004G003082P04LogP5 q11EdgeS004G003082P04LogP6 q11EdgeS004G003082P04LogP5_exact hBridge19
def q11EdgeS004G003082P04LogPositive : QI := ⟨((127330659997 : Rat) / 137438953472), ((1018645279981 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P04LogPositive_exact : logPos q11EdgeS004G003082P04LogArgument q11EdgeS004G003082P04LogK = q11EdgeS004G003082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P04LogArgument q11EdgeS004G003082P04LogK q11EdgeS004G003082P04LogDown q11EdgeS004G003082P04LogUp q11EdgeS004G003082P04LogY q11EdgeS004G003082P04LogH0 q11EdgeS004G003082P04LogP6 q11EdgeS004G003082P04LogPositive
    q11EdgeS004G003082P04LogDown_exact q11EdgeS004G003082P04LogUp_exact q11EdgeS004G003082P04LogY_exact q11EdgeS004G003082P04LogH0_exact q11EdgeS004G003082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P04LogDown = N3.frac (694213471797) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082P04LogUp = N3.frac (1388426943595) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P04LogY = N3.frac (144457657909) (1243969285685) := rfl
  have hBridge7 : q11EdgeS004G003082P04LogH0 = N3.frac (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084) (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875) := rfl
  have hBridge8 : q11EdgeS004G003082P04LogP6 = N3.frac (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681) (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (694213471797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694213471796 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1243969285685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1243969285684 rfl
  have hInt15 : (0 : Int) * 1243969285685 ≤ (144457657909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144457657909 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G003082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144457657909 : Int) * (882460907361521032510993527224195811284891013767501718486302642718444345705552841441849633981496342157740098275037393262084 : Int) * (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) = (127478235873696345104381570237466156854223507807173972510663928464063683096588085610729632741915860231357634033147392750037232052422356 : Int) * 1243969285685 * 878479779790324813878625877286660137384873060015918756659644293883175902734114824728846894277215506476132364195801279296875 := rfl
  have hBridge21 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0) = N3.frac (127478235873696345104381570237466156854223507807173972510663928464063683096588085610729632741915860231357634033147392750037232052422356) (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (127478235873696345104381570237466156854223507807173972510663928464063683096588085610729632741915860231357634033147392750037232052422356 : Int) * (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) = (254956471747392690208763140474932313708447015614347945021327856928127366193176171221459265483831720462715268066294785500074464104844712 : Int) * 1 * 1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) = N3.frac (254956471747392690208763140474932313708447015614347945021327856928127366193176171221459265483831720462715268066294785500074464104844712) (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17081481997992935400698191532580826280917136653540102666749092010506065883333897798805837700034036936759300560170497062544566860437151997502641029903564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144457657909 : Int) * (82582273030771291916259232885708560494100513790228827103595633079246501001556548545593400116167757352160786769181456438079159909729681 : Int) * (17081481997992935400698191532580826280917136653540102666749092010506065883333897798805837700034036936759300560170497062544566860437151997502641029903564453125 : Int) = (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * 1243969285685 * 13731433882297908337281916346947998465458701180633163589738773133401767461608738263665289765915171649199849802134463430970049562134219453369140625 := rfl
  have hBridge31 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) = N3.frac (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029) (17081481997992935400698191532580826280917136653540102666749092010506065883333897798805837700034036936759300560170497062544566860437151997502641029903564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1243969285685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (144457657909 : Int) * (144457657909 : Int) * (1547459583727649145919225 : Int) = (20868014928553670252281 : Int) * 1243969285685 * 1243969285685 := rfl
  have hBridge36 : (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) = N3.frac (20868014928553670252281) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G003082P04LogY ^ 2) = (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogY) := pow_two q11EdgeS004G003082P04LogY
  have hBridge38 : (q11EdgeS004G003082P04LogY ^ 2) = N3.frac (20868014928553670252281) (1547459583727649145919225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1547459583727649145919225 - (20868014928553670252281 : Int) * 1) * (1547459583727649145919225 : Int) = (1526591568799095475666944 : Int) * 1 * 1547459583727649145919225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2)) = N3.frac (1526591568799095475666944) (1547459583727649145919225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17081481997992935400698191532580826280917136653540102666749092010506065883333897798805837700034036936759300560170497062544566860437151997502641029903564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1547459583727649145919225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16851132446324984861473406473621205918834637842636430783274423018639332638802557520628756998740177574266014882188297494494394718148881114837968486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1526591568799095475666944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * 1547459583727649145919225 * (16851132446324984861473406473621205918834637842636430783274423018639332638802557520628756998740177574266014882188297494494394718148881114837968486400000000000 : Int) = (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * 17081481997992935400698191532580826280917136653540102666749092010506065883333897798805837700034036936759300560170497062544566860437151997502641029903564453125 * (1526591568799095475666944 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))) = N3.frac (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029) (16851132446324984861473406473621205918834637842636430783274423018639332638802557520628756998740177574266014882188297494494394718148881114837968486400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16851132446324984861473406473621205918834637842636430783274423018639332638802557520628756998740177574266014882188297494494394718148881114837968486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * (8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 : Int) = (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * 1 * 16851132446324984861473406473621205918834637842636430783274423018639332638802557520628756998740177574266014882188297494494394718148881114837968486400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2)))) = N3.frac (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029) (8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G003082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G003082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G003082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1388426943595 : Int) * 549755813888 - (694213471797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G003082P04LogUp - q11EdgeS004G003082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1388426943594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (694213471797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1388426943594 : Int) = (1 : Int) * 1099511627776 * (694213471797 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G003082P04LogUp - q11EdgeS004G003082P04LogDown) / q11EdgeS004G003082P04LogDown) = N3.frac (1) (1388426943594) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (278043685364362250214311206814749897660771524403501107924027979807548988540242199090374490479212929975389245556106908659157512849456538394826480025600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((254956471747392690208763140474932313708447015614347945021327856928127366193176171221459265483831720462715268066294785500074464104844712 : Int) * 8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 - (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * 1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375) * (278043685364362250214311206814749897660771524403501107924027979807548988540242199090374490479212929975389245556106908659157512849456538394826480025600000000000 : Int) = (64869066696328733476168465875574734999298692343851597929607749720208330344109717994956121262099162443746933825351843375666077818287850500594608414044089264731 : Int) * 1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 * 8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) = N3.frac (64869066696328733476168465875574734999298692343851597929607749720208330344109717994956121262099162443746933825351843375666077818287850500594608414044089264731) (278043685364362250214311206814749897660771524403501107924027979807548988540242199090374490479212929975389245556106908659157512849456538394826480025600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G003082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (278043685364362250214311206814749897660771524403501107924027979807548988540242199090374490479212929975389245556106908659157512849456538394826480025600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((64869066696328733476168465875574734999298692343851597929607749720208330344109717994956121262099162443746933825351843375666077818287850500594608414044089264731 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 278043685364362250214311206814749897660771524403501107924027979807548988540242199090374490479212929975389245556106908659157512849456538394826480025600000000000) * (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 : Int) = (2515568977335282784604135635768967502241864077671575866690279222651660274852874622187490916088698373960078744790931290910226213171735593208587933250975692799712520323 : Int) * 278043685364362250214311206814749897660771524403501107924027979807548988540242199090374490479212929975389245556106908659157512849456538394826480025600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogK : Rat) * L2.lo)) = N3.frac (2515568977335282784604135635768967502241864077671575866690279222651660274852874622187490916088698373960078744790931290910226213171735593208587933250975692799712520323) (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((254956471747392690208763140474932313708447015614347945021327856928127366193176171221459265483831720462715268066294785500074464104844712 : Int) * 8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 + (11929641746826795918056953339166450126929604033770012892561525267228075329168081766318082883389522751634162577066708178078424923301837578561697029 : Int) * 1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375) * (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 : Int) = (12973813339423217966291806881233298783936735610445790359167314114223478202349354193336242931735231182810128465391939621150496111608205309106505938845832253729 : Int) * 1092801864154486457794724806857643077082024504392402590450891048928040542563361856998712644887758487961919868590161186883142772802734375 * 8425566223162492430736703236810602959417318921318215391637211509319666319401278760314378499370088787133007441094148747247197359074440557418984243200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) = N3.frac (12973813339423217966291806881233298783936735610445790359167314114223478202349354193336242931735231182810128465391939621150496111608205309106505938845832253729) (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1388426943594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12973813339423217966291806881233298783936735610445790359167314114223478202349354193336242931735231182810128465391939621150496111608205309106505938845832253729 : Int) * 1388426943594 + (1 : Int) * 55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000) * (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 : Int) = (12973813339463269578174911768938072990458536088685432832603781122025950812049237457231041738635483338747362251389105321664350916301808657440470759325832253729 : Int) * 55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 * 1388426943594 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogUp - q11EdgeS004G003082P04LogDown) / q11EdgeS004G003082P04LogDown)) = N3.frac (12973813339463269578174911768938072990458536088685432832603781122025950812049237457231041738635483338747362251389105321664350916301808657440470759325832253729) (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G003082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12973813339463269578174911768938072990458536088685432832603781122025950812049237457231041738635483338747362251389105321664350916301808657440470759325832253729 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000) * (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 : Int) = (2515568977344927456625465095285373676101320125585543797657778513807177118837840415849665099874035253345628079967424417498420217163701410545178781839203510595697153917 : Int) * 55608737072872450042862241362949979532154304880700221584805595961509797708048439818074898095842585995077849111221381731831502569891307678965296005120000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogUp - q11EdgeS004G003082P04LogDown) / q11EdgeS004G003082P04LogDown)) + ((q11EdgeS004G003082P04LogK : Rat) * L2.hi)) = N3.frac (2515568977344927456625465095285373676101320125585543797657778513807177118837840415849665099874035253345628079967424417498420217163701410545178781839203510595697153917) (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1018645279976 : Int) * 2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 ≤ (2515568977335282784604135635768967502241864077671575866690279222651660274852874622187490916088698373960078744790931290910226213171735593208587933250975692799712520323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2532648637652175722414499760371540471216229495518666703225657821593734409829695934931365188801051642231996544963282805221472628521280444963055786421235965189211291648 rfl
  have hInt114 : (2515568977335282784604135635768967502241864077671575866690279222651660274852874622187490916088698373960078744790931290910226213171735593208587933250975692799712520323 : Int) * 1099511627776 < ((1018645279976 : Int)+1) * 2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182621727234174377334633118678751498127242422484273803844927918714361181383606790560573194785012127058914056170573724653112457899193562798921557578764034810788708351 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogK : Rat) * L2.lo))) = N3.frac (1018645279976) 1099511627776 := root129_rdn_cert (1018645279976 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1018645279981 : Int)-1) * 2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 < (2515568977344927456625465095285373676101320125585543797657778513807177118837840415849665099874035253345628079967424417498420217163701410545178781839203510595697153917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2275996211644373547884014241956952085657070808644848845471799952857326306153366086023549268186324776928928006688671239012510128744669231662665906408641124811084398591 rfl
  have hInt118 : (2515568977344927456625465095285373676101320125585543797657778513807177118837840415849665099874035253345628079967424417498420217163701410545178781839203510595697153917 : Int) * 1099511627776 ≤ (1018645279981 : Int) * 2715270364886350099749132879050291969343471918002940507070585740308095591213302725491938383586063769290910601133856529874585086420474007761977344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439274153241976551865118637093339883686401109358091661598785787450769285059936639468389115399738992361982594445185290862074957675804776099311437591358875188915601408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogUp - q11EdgeS004G003082P04LogDown) / q11EdgeS004G003082P04LogDown)) + ((q11EdgeS004G003082P04LogK : Rat) * L2.hi))) = N3.frac (1018645279981) 1099511627776 := root129_rup_cert (1018645279981 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G003082P04LogPositive.lo = N3.frac (127330659997) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G003082P04LogPositive.hi = N3.frac (1018645279981) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1018645279976 : Int) * 137438953472 = (127330659997 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogK : Rat) * L2.lo))) = q11EdgeS004G003082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1018645279981 : Int) * 1099511627776 = (1018645279981 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P04LogY * q11EdgeS004G003082P04LogP6) / ((1 : Rat) - (q11EdgeS004G003082P04LogY ^ 2))))) + ((q11EdgeS004G003082P04LogUp - q11EdgeS004G003082P04LogDown) / q11EdgeS004G003082P04LogDown)) + ((q11EdgeS004G003082P04LogK : Rat) * L2.hi))) = q11EdgeS004G003082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G003082P04LogValue : QI := ⟨((127330659997 : Rat) / 137438953472), ((1018645279981 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P04LogValue_exact : logI q11EdgeS004G003082P04LogArgument = q11EdgeS004G003082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P04LogArgument q11EdgeS004G003082P04LogK q11EdgeS004G003082P04LogPositive q11EdgeS004G003082P04LogValue q11EdgeS004G003082P04LogK_exact q11EdgeS004G003082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P04LogArgument = N3.frac (116692392682538155435707664977951927040681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (116692392682538155435707664977951927040681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116692392682538155435707664977951927040680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P04LogPositive.lo = N3.frac (127330659997) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G003082P04LogPositive.hi = N3.frac (1018645279981) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082P04LogValue.lo = N3.frac (127330659997) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G003082P04LogValue.hi = N3.frac (1018645279981) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (127330659997 : Int) * 137438953472 = (127330659997 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G003082P04LogPositive.lo = q11EdgeS004G003082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1018645279981 : Int) * 1099511627776 = (1018645279981 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082P04LogPositive.hi = q11EdgeS004G003082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P04AtanMagnitude : Rat := ((317818792277274185459 : Rat) / 125234212410000000000)
def q11EdgeS004G003082P04AtanReduced : Rat := ((125234212410000000000 : Rat) / 317818792277274185459)
def q11EdgeS004G003082P04AtanRatio : Rat := ((-67350367457274185459 : Rat) / 760871796964548370918)
def q11EdgeS004G003082P04AtanDown : Rat := ((-6082867085 : Rat) / 68719476736)
def q11EdgeS004G003082P04AtanUp : Rat := ((-97325873359 : Rat) / 1099511627776)
def q11EdgeS004G003082P04AtanIndex : Nat := 2
theorem q11EdgeS004G003082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P04AtanArgument = q11EdgeS004G003082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P04AtanArgument = N3.frac (317818792277274185459) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (317818792277274185459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317818792277274185459 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P04AtanMagnitude = N3.frac (317818792277274185459) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317818792277274185459 : Int) * 125234212410000000000 = (317818792277274185459 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P04AtanArgument = q11EdgeS004G003082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P04AtanMagnitude = q11EdgeS004G003082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P04AtanMagnitude = N3.frac (317818792277274185459) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (317818792277274185459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192584579867274185458 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (317818792277274185459 : Int) = (125234212410000000000 : Int) * 1 * (317818792277274185459 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P04AtanMagnitude) = N3.frac (125234212410000000000) (317818792277274185459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P04AtanReduced = N3.frac (125234212410000000000) (317818792277274185459) := rfl
  have hInt14 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 317818792277274185459 = (125234212410000000000 : Int) * 317818792277274185459 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P04AtanMagnitude) = q11EdgeS004G003082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P04AtanIndex_exact : atIdx q11EdgeS004G003082P04AtanReduced = q11EdgeS004G003082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P04AtanReduced = N3.frac (125234212410000000000) (317818792277274185459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (317818792277274185459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317818792277274185458 rfl
  have hInt12 : (1 : Int) * 317818792277274185459 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684054907002725814541 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (317818792277274185459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317818792277274185458 rfl
  have hInt24 : (3 : Int) * 317818792277274185459 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48417322448177443623 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (317818792277274185459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317818792277274185458 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (125234212410000000000 : Int) * 8 < (5 : Int) * 317818792277274185459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587220262106370927294 rfl
  have hBridge37 : q11EdgeS004G003082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G003082P04AtanIndex]
theorem q11EdgeS004G003082P04AtanRatio_exact : (q11EdgeS004G003082P04AtanReduced - (q11EdgeS004G003082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P04AtanReduced * ((q11EdgeS004G003082P04AtanIndex : Rat) / 4)) = q11EdgeS004G003082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P04AtanReduced = N3.frac (125234212410000000000) (317818792277274185459) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G003082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G003082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (635637584554548370918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 2 - (1 : Int) * 317818792277274185459) * (635637584554548370918 : Int) = (-67350367457274185459 : Int) * 317818792277274185459 * 2 := rfl
  have hBridge16 : (q11EdgeS004G003082P04AtanReduced - ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-67350367457274185459) (635637584554548370918) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (1 : Int) * (317818792277274185459 : Int) = (62617106205000000000 : Int) * 317818792277274185459 * 2 := rfl
  have hBridge22 : (q11EdgeS004G003082P04AtanReduced * ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (62617106205000000000) (317818792277274185459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 317818792277274185459 + (62617106205000000000 : Int) * 1) * (317818792277274185459 : Int) = (380435898482274185459 : Int) * 1 * 317818792277274185459 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P04AtanReduced * ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (380435898482274185459) (317818792277274185459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (635637584554548370918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (317818792277274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (760871796964548370918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380435898482274185459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-67350367457274185459 : Int) * 317818792277274185459 * (760871796964548370918 : Int) = (-67350367457274185459 : Int) * 635637584554548370918 * (380435898482274185459 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P04AtanReduced - ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P04AtanReduced * ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-67350367457274185459) (760871796964548370918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P04AtanRatio = N3.frac (-67350367457274185459) (760871796964548370918) := rfl
  have hInt35 : (760871796964548370918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (760871796964548370918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-67350367457274185459 : Int) * 760871796964548370918 = (-67350367457274185459 : Int) * 760871796964548370918 := rfl
  have hBridge38 : ((q11EdgeS004G003082P04AtanReduced - ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P04AtanReduced * ((q11EdgeS004G003082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P04AtanDown_exact : rdn q11EdgeS004G003082P04AtanRatio = q11EdgeS004G003082P04AtanDown := by
  have hBridge1 : q11EdgeS004G003082P04AtanRatio = N3.frac (-67350367457274185459) (760871796964548370918) := rfl
  have hInt2 : 0 < (760871796964548370918 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-97325873360 : Int) * 760871796964548370918 ≤ (-67350367457274185459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307989371589975235296 rfl
  have hInt4 : (-67350367457274185459 : Int) * 1099511627776 < ((-97325873360 : Int)+1) * 760871796964548370918 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452882425374573135621 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P04AtanRatio) = N3.frac (-97325873360) 1099511627776 := root129_rdn_cert (-97325873360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97325873360 : Int) * 68719476736 = (-6082867085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P04AtanRatio) = q11EdgeS004G003082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P04AtanUp_exact : rup q11EdgeS004G003082P04AtanRatio = q11EdgeS004G003082P04AtanUp := by
  have hBridge1 : q11EdgeS004G003082P04AtanRatio = N3.frac (-67350367457274185459) (760871796964548370918) := rfl
  have hInt2 : 0 < (760871796964548370918 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-97325873359 : Int)-1) * 760871796964548370918 < (-67350367457274185459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307989371589975235295 rfl
  have hInt4 : (-67350367457274185459 : Int) * 1099511627776 ≤ (-97325873359 : Int) * 760871796964548370918 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452882425374573135622 rfl
  have hBridge5 : (rup q11EdgeS004G003082P04AtanRatio) = N3.frac (-97325873359) 1099511627776 := root129_rup_cert (-97325873359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P04AtanUp = N3.frac (-97325873359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97325873359 : Int) * 1099511627776 = (-97325873359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P04AtanRatio) = q11EdgeS004G003082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P04AtanH0 : Rat := ((1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS004G003082P04AtanH1 : Rat := ((114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951 : Rat) / (693 * 2 ^ 288))
def q11EdgeS004G003082P04AtanH2 : Rat := ((72575439144731567071837038557729462031194868484876392483540764788573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS004G003082P04AtanH3 : Rat := ((2194405542956952432602647955669505431124893359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS004G003082P04AtanH4 : Rat := ((51613019863802109775631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G003082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P04AtanP1 : Rat := ((37001271973776397225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G003082P04AtanP2 : Rat := ((1369094127677370682492217742500987700625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G003082P04AtanP3 : Rat := ((50658224175890540301923684439398441071327058493649380765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G003082P04AtanP4 : Rat := ((1874418730440660575862985110426573965352910613674704786293807653677524625390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G003082P04AtanP5 : Rat := ((69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G003082P04AtanP6 : Rat := ((2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G003082P04AtanH6_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 6 0 = q11EdgeS004G003082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P04AtanH5_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 5 1 = q11EdgeS004G003082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37001271973776397225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH6)) = q11EdgeS004G003082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P04AtanDown ^ 2) 5 0 q11EdgeS004G003082P04AtanH6 q11EdgeS004G003082P04AtanH5 q11EdgeS004G003082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0979e9648dfe8b01 : q11EdgeS004G003082P04AtanH4 = N3.frac (51613019863802109775631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanH4_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 4 2 = q11EdgeS004G003082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH4 = N3.frac (51613019863802109775631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0979e9648dfe8b01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37001271973776397225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-37001271973776397225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH5) = N3.frac (-37001271973776397225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-37001271973776397225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51613019863802109775631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH5)) = N3.frac (51613019863802109775631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51613019863802109775631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51613019863802109775631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH5)) = q11EdgeS004G003082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P04AtanDown ^ 2) 4 1 q11EdgeS004G003082P04AtanH5 q11EdgeS004G003082P04AtanH4 q11EdgeS004G003082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1156af4c0255b02 : q11EdgeS004G003082P04AtanH3 = N3.frac (2194405542956952432602647955669505431124893359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanH3_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 3 3 = q11EdgeS004G003082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH3 = N3.frac (2194405542956952432602647955669505431124893359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a1156af4c0255b02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P04AtanH4 = N3.frac (51613019863802109775631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0979e9648dfe8b01
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-37001271973776397225 : Int) * (51613019863802109775631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1909747385368465487055450474668908281023975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH4) = N3.frac (-1909747385368465487055450474668908281023975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1909747385368465487055450474668908281023975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2194405542956952432602647955669505431124893359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH4)) = N3.frac (2194405542956952432602647955669505431124893359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2194405542956952432602647955669505431124893359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2194405542956952432602647955669505431124893359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH4)) = q11EdgeS004G003082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P04AtanDown ^ 2) 3 2 q11EdgeS004G003082P04AtanH4 q11EdgeS004G003082P04AtanH3 q11EdgeS004G003082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b6fce4495dc0f8c : q11EdgeS004G003082P04AtanH2 = N3.frac (72575439144731567071837038557729462031194868484876392483540764788573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanH2_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 2 4 = q11EdgeS004G003082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH2 = N3.frac (72575439144731567071837038557729462031194868484876392483540764788573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0b6fce4495dc0f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P04AtanH3 = N3.frac (2194405542956952432602647955669505431124893359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a1156af4c0255b02
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37001271973776397225 : Int) * (2194405542956952432602647955669505431124893359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-81195796315712661964030925410829513159886525540828323139348528775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH3) = N3.frac (-81195796315712661964030925410829513159886525540828323139348528775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-81195796315712661964030925410829513159886525540828323139348528775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72575439144731567071837038557729462031194868484876392483540764788573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH3)) = N3.frac (72575439144731567071837038557729462031194868484876392483540764788573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72575439144731567071837038557729462031194868484876392483540764788573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72575439144731567071837038557729462031194868484876392483540764788573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH3)) = q11EdgeS004G003082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P04AtanDown ^ 2) 2 3 q11EdgeS004G003082P04AtanH3 q11EdgeS004G003082P04AtanH2 q11EdgeS004G003082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c1968d07ad93783 : q11EdgeS004G003082P04AtanH1 = N3.frac (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanH1_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 1 5 = q11EdgeS004G003082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH1 = N3.frac (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6c1968d07ad93783
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P04AtanH2 = N3.frac (72575439144731567071837038557729462031194868484876392483540764788573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0b6fce4495dc0f8c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37001271973776397225 : Int) * (72575439144731567071837038557729462031194868484876392483540764788573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-537076712482094118571731890890782227671931499118528078979296549913328664704150957781985 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH2) = N3.frac (-537076712482094118571731890890782227671931499118528078979296549913328664704150957781985) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-537076712482094118571731890890782227671931499118528078979296549913328664704150957781985 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH2)) = N3.frac (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH2)) = q11EdgeS004G003082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P04AtanDown ^ 2) 1 4 q11EdgeS004G003082P04AtanH2 q11EdgeS004G003082P04AtanH1 q11EdgeS004G003082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_814f78f576bd52d7 : q11EdgeS004G003082P04AtanH0 = N3.frac (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanH0_exact : hsum (-q11EdgeS004G003082P04AtanDown ^ 2) 0 6 = q11EdgeS004G003082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge8 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (-37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P04AtanH0 = N3.frac (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_814f78f576bd52d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P04AtanH1 = N3.frac (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6c1968d07ad93783
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37001271973776397225 : Int) * (114344590898178620219321567431024831835533439335068794649767882112406515145191058790353951 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-4230895306553704300136100364352618877199259652716176566195801944711529854990557505780365740025757987324185975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH1) = N3.frac (-4230895306553704300136100364352618877199259652716176566195801944711529854990557505780365740025757987324185975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-4230895306553704300136100364352618877199259652716176566195801944711529854990557505780365740025757987324185975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH1)) = N3.frac (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P04AtanDown ^ 2)) * q11EdgeS004G003082P04AtanH1)) = q11EdgeS004G003082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P04AtanDown ^ 2) 0 5 q11EdgeS004G003082P04AtanH1 q11EdgeS004G003082P04AtanH0 q11EdgeS004G003082P04AtanH1_exact hBridge33
theorem q11EdgeS004G003082P04AtanP0_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fedc650e6afaa6cc : q11EdgeS004G003082P04AtanP1 = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanP1_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP1 = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fedc650e6afaa6cc
  have hBridge2 : q11EdgeS004G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge10 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37001271973776397225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04AtanP0 * (q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37001271973776397225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (37001271973776397225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P04AtanP0 * (q11EdgeS004G003082P04AtanDown ^ 2)) = q11EdgeS004G003082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04AtanDown ^ 2) 0 q11EdgeS004G003082P04AtanP0 q11EdgeS004G003082P04AtanP1 q11EdgeS004G003082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb6936542fea60c7 : q11EdgeS004G003082P04AtanP2 = N3.frac (1369094127677370682492217742500987700625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanP2_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP2 = N3.frac (1369094127677370682492217742500987700625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fb6936542fea60c7
  have hBridge2 : q11EdgeS004G003082P04AtanP1 = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fedc650e6afaa6cc
  have hBridge3 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge10 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37001271973776397225 : Int) * (37001271973776397225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1369094127677370682492217742500987700625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04AtanP1 * (q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (1369094127677370682492217742500987700625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1369094127677370682492217742500987700625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1369094127677370682492217742500987700625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P04AtanP1 * (q11EdgeS004G003082P04AtanDown ^ 2)) = q11EdgeS004G003082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04AtanDown ^ 2) 1 q11EdgeS004G003082P04AtanP1 q11EdgeS004G003082P04AtanP2 q11EdgeS004G003082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_43019717b68a871b : q11EdgeS004G003082P04AtanP3 = N3.frac (50658224175890540301923684439398441071327058493649380765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanP3_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP3 = N3.frac (50658224175890540301923684439398441071327058493649380765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_43019717b68a871b
  have hBridge2 : q11EdgeS004G003082P04AtanP2 = N3.frac (1369094127677370682492217742500987700625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fb6936542fea60c7
  have hBridge3 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge10 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1369094127677370682492217742500987700625 : Int) * (37001271973776397225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (50658224175890540301923684439398441071327058493649380765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04AtanP2 * (q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (50658224175890540301923684439398441071327058493649380765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50658224175890540301923684439398441071327058493649380765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (50658224175890540301923684439398441071327058493649380765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P04AtanP2 * (q11EdgeS004G003082P04AtanDown ^ 2)) = q11EdgeS004G003082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04AtanDown ^ 2) 2 q11EdgeS004G003082P04AtanP2 q11EdgeS004G003082P04AtanP3 q11EdgeS004G003082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a461444a3835f6d0 : q11EdgeS004G003082P04AtanP4 = N3.frac (1874418730440660575862985110426573965352910613674704786293807653677524625390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanP4_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP4 = N3.frac (1874418730440660575862985110426573965352910613674704786293807653677524625390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a461444a3835f6d0
  have hBridge2 : q11EdgeS004G003082P04AtanP3 = N3.frac (50658224175890540301923684439398441071327058493649380765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_43019717b68a871b
  have hBridge3 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge10 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50658224175890540301923684439398441071327058493649380765625 : Int) * (37001271973776397225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1874418730440660575862985110426573965352910613674704786293807653677524625390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04AtanP3 * (q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (1874418730440660575862985110426573965352910613674704786293807653677524625390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1874418730440660575862985110426573965352910613674704786293807653677524625390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1874418730440660575862985110426573965352910613674704786293807653677524625390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P04AtanP3 * (q11EdgeS004G003082P04AtanDown ^ 2)) = q11EdgeS004G003082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04AtanDown ^ 2) 3 q11EdgeS004G003082P04AtanP3 q11EdgeS004G003082P04AtanP4 q11EdgeS004G003082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6657cc75d5be0c2 : q11EdgeS004G003082P04AtanP5 = N3.frac (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanP5_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP5 = N3.frac (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b6657cc75d5be0c2
  have hBridge2 : q11EdgeS004G003082P04AtanP4 = N3.frac (1874418730440660575862985110426573965352910613674704786293807653677524625390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a461444a3835f6d0
  have hBridge3 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge10 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1874418730440660575862985110426573965352910613674704786293807653677524625390625 : Int) * (37001271973776397225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04AtanP4 * (q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P04AtanP4 * (q11EdgeS004G003082P04AtanDown ^ 2)) = q11EdgeS004G003082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04AtanDown ^ 2) 4 q11EdgeS004G003082P04AtanP4 q11EdgeS004G003082P04AtanP5 q11EdgeS004G003082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ac95c842341798c : q11EdgeS004G003082P04AtanP6 = N3.frac (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanP6_exact : (q11EdgeS004G003082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P04AtanP6 = N3.frac (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_0ac95c842341798c
  have hBridge2 : q11EdgeS004G003082P04AtanP5 = N3.frac (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b6657cc75d5be0c2
  have hBridge3 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6082867085 : Int) * (-6082867085 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37001271973776397225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P04AtanDown ^ 2) = (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanDown) := pow_two q11EdgeS004G003082P04AtanDown
  have hBridge10 : (q11EdgeS004G003082P04AtanDown ^ 2) = N3.frac (37001271973776397225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69355877237775549606087263152810024958575635136693330694272107528243812598482448153475570791015625 : Int) * (37001271973776397225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P04AtanP5 * (q11EdgeS004G003082P04AtanDown ^ 2)) = N3.frac (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P04AtanP5 * (q11EdgeS004G003082P04AtanDown ^ 2)) = q11EdgeS004G003082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P04AtanDown ^ 2) 5 q11EdgeS004G003082P04AtanP5 q11EdgeS004G003082P04AtanP6 q11EdgeS004G003082P04AtanP5_exact hBridge19
def q11EdgeS004G003082P04AtanSeries : QI := ⟨((-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065 : Rat) / (9009 * 2 ^ 468)), ((-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS004G003082P04AtanShifted : QI := ⟨((1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603 : Rat) / (4295825958251953125 * 2 ^ 468)), ((245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS004G003082P04AtanPositive : QI := ⟨((782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431 : Rat) / (859165191650390625 * 2 ^ 468)), ((3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G003082P04AtanValue : QI := ⟨((1314395757361 : Rat) / 1099511627776), ((1314395757363 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ac7774f0a4a14ac3 : q11EdgeS004G003082P04AtanSeries.lo = N3.frac (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_717bcfe01e6b5402 : q11EdgeS004G003082P04AtanSeries.hi = N3.frac (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanSeries_exact : atser q11EdgeS004G003082P04AtanRatio = q11EdgeS004G003082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P04AtanRatio q11EdgeS004G003082P04AtanDown q11EdgeS004G003082P04AtanUp q11EdgeS004G003082P04AtanH0 q11EdgeS004G003082P04AtanP6 q11EdgeS004G003082P04AtanSeries
    q11EdgeS004G003082P04AtanDown_exact q11EdgeS004G003082P04AtanUp_exact q11EdgeS004G003082P04AtanH0_exact q11EdgeS004G003082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P04AtanDown = N3.frac (-6082867085) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G003082P04AtanUp = N3.frac (-97325873359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P04AtanH0 = N3.frac (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_814f78f576bd52d7
  have hBridge7 : q11EdgeS004G003082P04AtanP6 = N3.frac (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_0ac95c842341798c
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6082867085 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6082867084 rfl
  have hBridge11 : q11EdgeS004G003082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-6082867085 : Int) * (1623309114555712722627273953210657941094148746740749493833956841327109324549433093814563040140618953213806752393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (-9874373581711439319185179453262941261075466297643306124272986525419241028498329021774322610528904802031420061682124684405 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanH0) = N3.frac (-9874373581711439319185179453262941261075466297643306124272986525419241028498329021774322610528904802031420061682124684405) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G003082P04AtanDown) = N3.frac (6082867085) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6082867085) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6082867085 : Int) * (2566255676654780811129237442175361186912861588714023823986732361547490276690723016418503052007348692785013711181640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) = N3.frac (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) / (13 : Rat)) = N3.frac (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-9874373581711439319185179453262941261075466297643306124272986525419241028498329021774322610528904802031420061682124684405 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanH0) - (((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) / (13 : Rat))) = N3.frac (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-9874373581711439319185179453262941261075466297643306124272986525419241028498329021774322610528904802031420061682124684405 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (15610192187217769103907640118158095361858778521149342996834727758761548268439541761424026800027544541459736885020498214111328125 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-606195340940887864623035701436009901274863296521613334492161025562265486028837960400545074017931099938441589793500177696488288957572757036550815 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanH0) + (((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) / (13 : Rat))) = N3.frac (-606195340940887864623035701436009901274863296521613334492161025562265486028837960400545074017931099938441589793500177696488288957572757036550815) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-97325873359 : Int) * 68719476736 - (-6082867085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G003082P04AtanUp - q11EdgeS004G003082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-606195340940887864623035701436009901274863296521613334492161025562265486028837960400545074017931099938441589793500177696488288957572757036550815 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanH0) + (((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P04AtanUp - q11EdgeS004G003082P04AtanDown)) = N3.frac (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G003082P04AtanSeries.lo = N3.frac (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ac7774f0a4a14ac3
  have hBridge53 : q11EdgeS004G003082P04AtanSeries.hi = N3.frac (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_717bcfe01e6b5402
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanH0) - (((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) / (13 : Rat))) = q11EdgeS004G003082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G003082P04AtanDown * q11EdgeS004G003082P04AtanH0) + (((-q11EdgeS004G003082P04AtanDown) * q11EdgeS004G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P04AtanUp - q11EdgeS004G003082P04AtanDown)) = q11EdgeS004G003082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5b276db643d1e659 : q11EdgeS004G003082P04AtanShifted.lo = N3.frac (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd0fb3d77c8e9adc : q11EdgeS004G003082P04AtanShifted.hi = N3.frac (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanShifted_exact : atanS q11EdgeS004G003082P04AtanReduced = q11EdgeS004G003082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P04AtanReduced q11EdgeS004G003082P04AtanRatio q11EdgeS004G003082P04AtanIndex q11EdgeS004G003082P04AtanSeries q11EdgeS004G003082P04AtanShifted
    q11EdgeS004G003082P04AtanIndex_exact q11EdgeS004G003082P04AtanRatio_exact q11EdgeS004G003082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P04AtanSeries.lo = N3.frac (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ac7774f0a4a14ac3
  have hBridge9 : q11EdgeS004G003082P04AtanSeries.hi = N3.frac (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_717bcfe01e6b5402
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-606195340940909500349407185263987917264067063641784870759191338551659098961511603906445131222812433639586427970234640891810927368097515337332065 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G003082P04AtanSeries.lo) = N3.frac (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-606195340934643119304452096168524417928627036250548619089145842680837773393398679560039853708439317582293541428730328341600467762920949989591711 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G003082P04AtanSeries.hi) = N3.frac (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P04AtanShifted.lo = N3.frac (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b276db643d1e659
  have hBridge21 : q11EdgeS004G003082P04AtanShifted.hi = N3.frac (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd0fb3d77c8e9adc
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G003082P04AtanSeries.lo) = q11EdgeS004G003082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G003082P04AtanSeries.hi) = q11EdgeS004G003082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f71567c57a7d3f5f : q11EdgeS004G003082P04AtanPositive.lo = N3.frac (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5dc57ce738da20f : q11EdgeS004G003082P04AtanPositive.hi = N3.frac (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P04AtanPositive_exact : atanP q11EdgeS004G003082P04AtanMagnitude = q11EdgeS004G003082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P04AtanMagnitude q11EdgeS004G003082P04AtanReduced q11EdgeS004G003082P04AtanShifted q11EdgeS004G003082P04AtanPositive
    q11EdgeS004G003082P04AtanReduced_exact q11EdgeS004G003082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P04AtanMagnitude = N3.frac (317818792277274185459) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (317818792277274185459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192584579867274185458 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P04AtanShifted.lo = N3.frac (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b276db643d1e659
  have hBridge24 : q11EdgeS004G003082P04AtanShifted.hi = N3.frac (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd0fb3d77c8e9adc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) - (245789337579502859797908720311971430739240704795317245713426307449073735901110907890345998177005936205085439069525015973236981225353763776850688816036760898961 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P04AtanShifted.hi) = N3.frac (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1228946687894526255656575242954593484269361960240764208225373448133931487944564282825088963407704327272333623368479948865187300001425697769832555507614018370603 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P04AtanShifted.lo) = N3.frac (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P04AtanPositive.lo = N3.frac (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f71567c57a7d3f5f
  have hBridge46 : q11EdgeS004G003082P04AtanPositive.hi = N3.frac (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f5dc57ce738da20f
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P04AtanShifted.hi) = q11EdgeS004G003082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P04AtanShifted.lo) = q11EdgeS004G003082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P04AtanValue_exact : atanI q11EdgeS004G003082P04AtanArgument = q11EdgeS004G003082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P04AtanArgument q11EdgeS004G003082P04AtanMagnitude q11EdgeS004G003082P04AtanPositive q11EdgeS004G003082P04AtanValue
    q11EdgeS004G003082P04AtanMagnitude_exact q11EdgeS004G003082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P04AtanArgument = N3.frac (317818792277274185459) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (317818792277274185459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317818792277274185459 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P04AtanPositive.lo = N3.frac (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f71567c57a7d3f5f
  have hBridge10 : q11EdgeS004G003082P04AtanPositive.hi = N3.frac (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f5dc57ce738da20f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1314395757361 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73088774618963665949525491947469369089399912229142329566118417556342033258567658403109490464746879611981084867504268857908842866557810181490630434981419155456 rfl
  have hInt13 : (782782244925208482954613492721918498025886284531218823506305901626555429991271831459067522444989878380003655014604467830952925698721322377711387506784276984431 : Int) * 1099511627776 < ((1314395757361 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 581720232098948581746360326578833915909795589614062510941476102885495901402792530721456027123282716601709870847580930842412479740661133408909369565018580844543 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P04AtanPositive.lo) = N3.frac (1314395757361) 1099511627776 := root129_rdn_cert (1314395757361 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1314395757363 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 376787246401774348714487948297921153730189838354145056876171500360540770549667512029314322067386656222895025248217262925822434363578795210589020840021869985791 rfl
  have hInt17 : (3913911224629030458122406047382803965748670131855073719998267484790294462530039276933024588068808750381225984991868210061104508511826862995485859171671644636117 : Int) * 1099511627776 ≤ (1314395757363 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2897257787187786889764941144333595271265787670861879145661801101848648902757133433593513265872761324845559753327208735575784178672515922741410979159978130014208 rfl
  have hBridge18 : (rup q11EdgeS004G003082P04AtanPositive.hi) = N3.frac (1314395757363) 1099511627776 := root129_rup_cert (1314395757363 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P04AtanValue.lo = N3.frac (1314395757361) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082P04AtanValue.hi = N3.frac (1314395757363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1314395757361 : Int) * 1099511627776 = (1314395757361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P04AtanPositive.lo) = q11EdgeS004G003082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1314395757363 : Int) * 1099511627776 = (1314395757363 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P04AtanPositive.hi) = q11EdgeS004G003082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P04 : EV := ⟨⟨((-106840902295 : Rat) / 1099511627776), ((-106840902289 : Rat) / 1099511627776)⟩, ⟨((127330659997 : Rat) / 274877906944), ((1018645279981 : Rat) / 2199023255552)⟩, ⟨((1314395757361 : Rat) / 1099511627776), ((1314395757363 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082P04AtU_exact : edge q11EdgeS004G003082P04U q11EdgeS004G003082Y = q11EdgeS004G003082P04 := by
  refine q11Edge082_exact q11EdgeS004G003082P04U q11EdgeS004G003082Y q11EdgeS004G003082P04LogArgument q11EdgeS004G003082P04AtanArgument q11EdgeS004G003082P04LogValue q11EdgeS004G003082P04AtanValue q11EdgeS004G003082P04
    q11EdgeS004G003082P04LogArgument_exact q11EdgeS004G003082P04AtanArgument_exact q11EdgeS004G003082P04LogValue_exact q11EdgeS004G003082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P04U = N3.frac (317818792277274185459) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (317818792277274185459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317818792277274185459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P04LogValue.lo = N3.frac (127330659997) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G003082P04LogValue.hi = N3.frac (1018645279981) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (127330659997 : Int) * (274877906944 : Int) = (127330659997 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) = N3.frac (127330659997) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1018645279981 : Int) * (2199023255552 : Int) = (1018645279981 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) = N3.frac (1018645279981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P04AtanValue.lo = N3.frac (1314395757361) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082P04AtanValue.hi = N3.frac (1314395757363) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((127330659997 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-147547246947 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) - (1 : Rat)) = N3.frac (-147547246947) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (968622764521527831764664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317818792277274185459 : Int) * (-147547246947 : Int) * (968622764521527831764664320000 : Int) = (-768742423418561815376186058093 : Int) * 214953574453150205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) - (1 : Rat))) = N3.frac (-768742423418561815376186058093) (968622764521527831764664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1314395757361 : Int) * (369287428973832485860278272 : Int) = (257198933543984836015640625 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.lo) = N3.frac (257198933543984836015640625) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (968622764521527831764664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59085988635813197737644523520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-768742423418561815376186058093 : Int) * 369287428973832485860278272 + (257198933543984836015640625 : Int) * 968622764521527831764664320000) * (59085988635813197737644523520000 : Int) = (-5741458461494696975444849543673 : Int) * 968622764521527831764664320000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.lo)) = N3.frac (-5741458461494696975444849543673) (59085988635813197737644523520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1018645279981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1180377975571 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1180377975571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317818792277274185459 : Int) * (-1180377975571 : Int) * (472687909086505581901156188160000 : Int) = (-375146302626669071942192425422089 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) - (1 : Rat))) = N3.frac (-375146302626669071942192425422089) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1314395757363 : Int) * (369287428973832485860278272 : Int) = (257198933544376192929421875 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.hi) = N3.frac (257198933544376192929421875) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-375146302626669071942192425422089 : Int) * 369287428973832485860278272 + (257198933544376192929421875 : Int) * 472687909086505581901156188160000) * (472687909086505581901156188160000 : Int) = (-45931667689867544992532425422089 : Int) * 472687909086505581901156188160000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.hi)) = N3.frac (-45931667689867544992532425422089) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59085988635813197737644523520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-106840902295 : Int) * 59085988635813197737644523520000 ≤ (-5741458461494696975444849543673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36075307895963157362838446538752 rfl
  have hInt80 : (-5741458461494696975444849543673 : Int) * 1099511627776 < ((-106840902295 : Int)+1) * 59085988635813197737644523520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23010680739850040374806076981247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.lo))) = N3.frac (-106840902295) 1099511627776 := root129_rdn_cert (-106840902295 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (472687909086505581901156188160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-106840902289 : Int)-1) * 472687909086505581901156188160000 < (-45931667689867544992532425422089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223176096868775896929014630055935 rfl
  have hInt84 : (-45931667689867544992532425422089 : Int) * 1099511627776 ≤ (-106840902289 : Int) * 472687909086505581901156188160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249511812217729684972141558104064 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.hi))) = N3.frac (-106840902289) 1099511627776 := root129_rup_cert (-106840902289 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P04.g.lo = N3.frac (-106840902295) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-106840902295 : Int) * 1099511627776 = (-106840902295 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.lo))) = q11EdgeS004G003082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P04.g.hi = N3.frac (-106840902289) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-106840902289 : Int) * 1099511627776 = (-106840902289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P04AtanValue.hi))) = q11EdgeS004G003082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P04.l.lo = N3.frac (127330659997) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (127330659997 : Int) * 274877906944 = (127330659997 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.lo) = q11EdgeS004G003082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P04.l.hi = N3.frac (1018645279981) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1018645279981 : Int) * 2199023255552 = (1018645279981 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P04LogValue.hi) = q11EdgeS004G003082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P04.a.lo = N3.frac (1314395757361) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1314395757361 : Int) * 1099511627776 = (1314395757361 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082P04AtanValue.lo = q11EdgeS004G003082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P04.a.hi = N3.frac (1314395757363) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1314395757363 : Int) * 1099511627776 = (1314395757363 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082P04AtanValue.hi = q11EdgeS004G003082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P04_exact : edge (q11EdgeS004G003082X - pinnedEdge 4) q11EdgeS004G003082Y = q11EdgeS004G003082P04 := by
  rw [q11EdgeS004G003082P04U_exact]
  exact q11EdgeS004G003082P04AtU_exact

end Li2Lean.P0.Q11Data
end
