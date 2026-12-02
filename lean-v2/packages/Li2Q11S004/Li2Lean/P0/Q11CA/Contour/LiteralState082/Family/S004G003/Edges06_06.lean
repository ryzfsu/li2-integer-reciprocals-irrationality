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
def q11EdgeS004G003082P06U : Rat := ((264080398663986634209 : Rat) / 214953574453150205000)
def q11EdgeS004G003082P06LogArgument : Rat := ((85422064916483111706164520772196369055681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082P06AtanArgument : Rat := ((88026799554662211403 : Rat) / 41744737470000000000)
theorem q11EdgeS004G003082P06U_exact : q11EdgeS004G003082X - pinnedEdge 6 = q11EdgeS004G003082P06U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (32 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (264080398663986634209 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 6) = N3.frac (264080398663986634209) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P06U = N3.frac (264080398663986634209) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (264080398663986634209 : Int) * 214953574453150205000 = (264080398663986634209 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 6) = q11EdgeS004G003082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P06LogArgument_exact : q11EdgeS004G003082P06U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P06LogArgument := by
  have hBridge1 : q11EdgeS004G003082P06U = N3.frac (264080398663986634209) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (264080398663986634209 : Int) * (264080398663986634209 : Int) * (46205039170185988452510448291542025000000 : Int) = (69738456958530113698064520772196369055681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082P06U * q11EdgeS004G003082P06U) = N3.frac (69738456958530113698064520772196369055681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06U ^ 2) = (q11EdgeS004G003082P06U * q11EdgeS004G003082P06U) := pow_two q11EdgeS004G003082P06U
  have hBridge8 : (q11EdgeS004G003082P06U ^ 2) = N3.frac (69738456958530113698064520772196369055681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((69738456958530113698064520772196369055681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (85422064916483111706164520772196369055681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P06U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P06LogArgument = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85422064916483111706164520772196369055681 : Int) * 46205039170185988452510448291542025000000 = (85422064916483111706164520772196369055681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P06U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P06AtanArgument_exact : q11EdgeS004G003082P06U / q11EdgeS004G003082Y = q11EdgeS004G003082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P06U = N3.frac (264080398663986634209) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (264080398663986634209 : Int) * 42990714890630041 * (41744737470000000000 : Int) = (88026799554662211403 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P06U / q11EdgeS004G003082Y) = N3.frac (88026799554662211403) (41744737470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P06AtanArgument = N3.frac (88026799554662211403) (41744737470000000000) := rfl
  have hInt10 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88026799554662211403 : Int) * 41744737470000000000 = (88026799554662211403 : Int) * 41744737470000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P06U / q11EdgeS004G003082Y) = q11EdgeS004G003082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P06LogK : Int := 1
def q11EdgeS004G003082P06LogDown : Rat := ((1016366995149 : Rat) / 1099511627776)
def q11EdgeS004G003082P06LogUp : Rat := ((508183497575 : Rat) / 549755813888)
def q11EdgeS004G003082P06LogY : Rat := ((-83144632627 : Rat) / 2115878622925)
theorem q11EdgeS004G003082P06LogK_exact : logRed q11EdgeS004G003082P06LogArgument = q11EdgeS004G003082P06LogK := by
  have hBridge1 : q11EdgeS004G003082P06LogArgument = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12888415134511378291783988161769438265279 : Int) * 85422064916483111706164520772196369055681 + (23827596601221163184826948567443136669760 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P06LogArgument.num = (85422064916483111706164520772196369055681 : Int) ∧ q11EdgeS004G003082P06LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (-12888415134511378291783988161769438265279) (23827596601221163184826948567443136669760) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 85422064916483111706164520772196369055681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (85422064916483111706164520772196369055681 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 85422064916483111706164520772196369055681 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85422064916483111706164520772196369055681 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (85422064916483111706164520772196369055681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P06LogArgument / pow2z (0 : Int)) = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt41 : (4 : Int) * 46205039170185988452510448291542025000000 < (85422064916483111706164520772196369055681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71446038068705381308451769150421007167042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85422064916483111706164520772196369055681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G003082P06LogDown_exact : rdn (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK) = q11EdgeS004G003082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogArgument = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92410078340371976905020896583084050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85422064916483111706164520772196369055681 : Int) * 1 * (92410078340371976905020896583084050000000 : Int) = (85422064916483111706164520772196369055681 : Int) * 46205039170185988452510448291542025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK) = N3.frac (85422064916483111706164520772196369055681) (92410078340371976905020896583084050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (92410078340371976905020896583084050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1016366995149 : Int) * 92410078340371976905020896583084050000000 ≤ (85422064916483111706164520772196369055681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21932623377679216693576901319378840195456 rfl
  have hInt18 : (85422064916483111706164520772196369055681 : Int) * 1099511627776 < ((1016366995149 : Int)+1) * 92410078340371976905020896583084050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70477454962692760211443995263705209804543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK)) = N3.frac (1016366995149) 1099511627776 := root129_rdn_cert (1016366995149 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P06LogDown = N3.frac (1016366995149) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1016366995149 : Int) * 1099511627776 = (1016366995149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK)) = q11EdgeS004G003082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P06LogUp_exact : rup (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK) = q11EdgeS004G003082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogArgument = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92410078340371976905020896583084050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85422064916483111706164520772196369055681 : Int) * 1 * (92410078340371976905020896583084050000000 : Int) = (85422064916483111706164520772196369055681 : Int) * 46205039170185988452510448291542025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK) = N3.frac (85422064916483111706164520772196369055681) (92410078340371976905020896583084050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (92410078340371976905020896583084050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1016366995150 : Int)-1) * 92410078340371976905020896583084050000000 < (85422064916483111706164520772196369055681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21932623377679216693576901319378840195455 rfl
  have hInt18 : (85422064916483111706164520772196369055681 : Int) * 1099511627776 ≤ (1016366995150 : Int) * 92410078340371976905020896583084050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70477454962692760211443995263705209804544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK)) = N3.frac (1016366995150) 1099511627776 := root129_rup_cert (1016366995150 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P06LogUp = N3.frac (508183497575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1016366995150 : Int) * 549755813888 = (508183497575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P06LogArgument / pow2z q11EdgeS004G003082P06LogK)) = q11EdgeS004G003082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P06LogY_exact : logCoordinate q11EdgeS004G003082P06LogDown = q11EdgeS004G003082P06LogY := by
  have hBridge1 : q11EdgeS004G003082P06LogDown = N3.frac (1016366995149) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1016366995149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-83144632627 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P06LogDown - (1 : Rat)) = N3.frac (-83144632627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1016366995149 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2115878622925 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P06LogDown + (1 : Rat)) = N3.frac (2115878622925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-83144632627 : Int) * 1099511627776 * (2115878622925 : Int) = (-83144632627 : Int) * 1099511627776 * (2115878622925 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P06LogDown - (1 : Rat)) / (q11EdgeS004G003082P06LogDown + (1 : Rat))) = N3.frac (-83144632627) (2115878622925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P06LogDown = ((q11EdgeS004G003082P06LogDown - (1 : Rat)) / (q11EdgeS004G003082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P06LogDown = N3.frac (-83144632627) (2115878622925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt23 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-83144632627 : Int) * 2115878622925 = (-83144632627 : Int) * 2115878622925 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P06LogDown = q11EdgeS004G003082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P06LogH0 : Rat := ((178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716 : Rat) / 178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875)
def q11EdgeS004G003082P06LogH1 : Rat := ((13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929 : Rat) / 39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875)
def q11EdgeS004G003082P06LogH2 : Rat := ((1778643932497305475164979675754574612054527004306603749490343819741476716576 : Rat) / 8883409853930407338937056775563579021414182164353238825765983977912841796875)
def q11EdgeS004G003082P06LogH3 : Rat := ((1986644366990749314157985051006695440132959099052383 : Rat) / 13889807855100692596768726274178209583293686114453125)
def q11EdgeS004G003082P06LogH4 : Rat := ((49308583085873046827402036 : Rat) / 443217292348148439220006875)
def q11EdgeS004G003082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P06LogP1 : Rat := ((6913029934678792921129 : Rat) / 4476942346950994335555625)
def q11EdgeS004G003082P06LogP2 : Rat := ((47789982877765075921964915980746840814634641 : Rat) / 20043012777923077340214612228251384680077469140625)
def q11EdgeS004G003082P06LogP3 : Rat := ((330373582211776934946629161900786906399526420505947903977264229689 : Rat) / 89731412665963710494313704803672515367820021862153927532989737150634765625)
def q11EdgeS004G003082P06LogP4 : Rat := ((2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881 : Rat) / 401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625)
def q11EdgeS004G003082P06LogP5 : Rat := ((15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649 : Rat) / 1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625)
def q11EdgeS004G003082P06LogP6 : Rat := ((109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721 : Rat) / 8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625)
theorem q11EdgeS004G003082P06LogH6_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 6 0 = q11EdgeS004G003082P06LogH6 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P06LogH5_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 5 1 = q11EdgeS004G003082P06LogH5 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6913029934678792921129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4476942346950994335555625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH6)) = q11EdgeS004G003082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 5 0 q11EdgeS004G003082P06LogH6 q11EdgeS004G003082P06LogH5 q11EdgeS004G003082P06LogH6_exact hBridge32
theorem q11EdgeS004G003082P06LogH4_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 4 2 = q11EdgeS004G003082P06LogH4 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH4 = N3.frac (49308583085873046827402036) (443217292348148439220006875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49246365816460937691111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6913029934678792921129 : Int) * (1 : Int) * (49246365816460937691111875 : Int) = (6913029934678792921129 : Int) * 4476942346950994335555625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH5) = N3.frac (6913029934678792921129) (49246365816460937691111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49246365816460937691111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443217292348148439220006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49246365816460937691111875 + (6913029934678792921129 : Int) * 9) * (443217292348148439220006875 : Int) = (49308583085873046827402036 : Int) * 9 * 49246365816460937691111875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH5)) = N3.frac (49308583085873046827402036) (443217292348148439220006875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443217292348148439220006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443217292348148439220006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49308583085873046827402036 : Int) * 443217292348148439220006875 = (49308583085873046827402036 : Int) * 443217292348148439220006875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH5)) = q11EdgeS004G003082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 4 1 q11EdgeS004G003082P06LogH5 q11EdgeS004G003082P06LogH4 q11EdgeS004G003082P06LogH5_exact hBridge32
theorem q11EdgeS004G003082P06LogH3_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 3 3 = q11EdgeS004G003082P06LogH3 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH3 = N3.frac (1986644366990749314157985051006695440132959099052383) (13889807855100692596768726274178209583293686114453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P06LogH4 = N3.frac (49308583085873046827402036) (443217292348148439220006875) := rfl
  have hInt19 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (443217292348148439220006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1984258265014384656681246610596887083327669444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6913029934678792921129 : Int) * (49308583085873046827402036 : Int) * (1984258265014384656681246610596887083327669444921875 : Int) = (340871710909236782391205772829765257898522018644 : Int) * 4476942346950994335555625 * 443217292348148439220006875 := rfl
  have hBridge23 : ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH4) = N3.frac (340871710909236782391205772829765257898522018644) (1984258265014384656681246610596887083327669444921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1984258265014384656681246610596887083327669444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13889807855100692596768726274178209583293686114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1984258265014384656681246610596887083327669444921875 + (340871710909236782391205772829765257898522018644 : Int) * 7) * (13889807855100692596768726274178209583293686114453125 : Int) = (1986644366990749314157985051006695440132959099052383 : Int) * 7 * 1984258265014384656681246610596887083327669444921875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH4)) = N3.frac (1986644366990749314157985051006695440132959099052383) (13889807855100692596768726274178209583293686114453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13889807855100692596768726274178209583293686114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13889807855100692596768726274178209583293686114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1986644366990749314157985051006695440132959099052383 : Int) * 13889807855100692596768726274178209583293686114453125 = (1986644366990749314157985051006695440132959099052383 : Int) * 13889807855100692596768726274178209583293686114453125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH4)) = q11EdgeS004G003082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 3 2 q11EdgeS004G003082P06LogH4 q11EdgeS004G003082P06LogH3 q11EdgeS004G003082P06LogH4_exact hBridge32
theorem q11EdgeS004G003082P06LogH2_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 2 4 = q11EdgeS004G003082P06LogH2 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH2 = N3.frac (1778643932497305475164979675754574612054527004306603749490343819741476716576) (8883409853930407338937056775563579021414182164353238825765983977912841796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P06LogH3 = N3.frac (1986644366990749314157985051006695440132959099052383) (13889807855100692596768726274178209583293686114453125) := rfl
  have hInt19 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13889807855100692596768726274178209583293686114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6913029934678792921129 : Int) * (1986644366990749314157985051006695440132959099052383 : Int) * (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) = (1961961711224007377568320641858807771690571435955984337147024158908357201 : Int) * 4476942346950994335555625 * 13889807855100692596768726274178209583293686114453125 := rfl
  have hBridge23 : ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH3) = N3.frac (1961961711224007377568320641858807771690571435955984337147024158908357201) (8883409853930407338937056775563579021414182164353238825765983977912841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8883409853930407338937056775563579021414182164353238825765983977912841796875 + (1961961711224007377568320641858807771690571435955984337147024158908357201 : Int) * 5) * (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) = (1778643932497305475164979675754574612054527004306603749490343819741476716576 : Int) * 5 * 8883409853930407338937056775563579021414182164353238825765983977912841796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH3)) = N3.frac (1778643932497305475164979675754574612054527004306603749490343819741476716576) (8883409853930407338937056775563579021414182164353238825765983977912841796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1778643932497305475164979675754574612054527004306603749490343819741476716576 : Int) * 8883409853930407338937056775563579021414182164353238825765983977912841796875 = (1778643932497305475164979675754574612054527004306603749490343819741476716576 : Int) * 8883409853930407338937056775563579021414182164353238825765983977912841796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH3)) = q11EdgeS004G003082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 2 3 q11EdgeS004G003082P06LogH3 q11EdgeS004G003082P06LogH2 q11EdgeS004G003082P06LogH3_exact hBridge32
theorem q11EdgeS004G003082P06LogH1_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 1 5 = q11EdgeS004G003082P06LogH1 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH1 = N3.frac (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929) (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P06LogH2 = N3.frac (1778643932497305475164979675754574612054527004306603749490343819741476716576) (8883409853930407338937056775563579021414182164353238825765983977912841796875) := rfl
  have hInt19 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8883409853930407338937056775563579021414182164353238825765983977912841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6913029934678792921129 : Int) * (1778643932497305475164979675754574612054527004306603749490343819741476716576 : Int) * (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) = (12295818748488679034745815962401670247876745379184172955585077192086383309434790784028762654934304 : Int) * 4476942346950994335555625 * 8883409853930407338937056775563579021414182164353238825765983977912841796875 := rfl
  have hBridge23 : ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH2) = N3.frac (12295818748488679034745815962401670247876745379184172955585077192086383309434790784028762654934304) (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 + (12295818748488679034745815962401670247876745379184172955585077192086383309434790784028762654934304 : Int) * 3) * (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) = (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929 : Int) * 3 * 39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH2)) = N3.frac (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929) (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929 : Int) * 39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 = (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929 : Int) * 39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH2)) = q11EdgeS004G003082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 1 4 q11EdgeS004G003082P06LogH2 q11EdgeS004G003082P06LogH1 q11EdgeS004G003082P06LogH2_exact hBridge32
theorem q11EdgeS004G003082P06LogH0_exact : hsum (q11EdgeS004G003082P06LogY ^ 2) 0 6 = q11EdgeS004G003082P06LogH0 := by
  have hBridge1 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt2 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge6 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge8 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P06LogH0 = N3.frac (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716) (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P06LogH1 = N3.frac (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929) (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875) := rfl
  have hInt19 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6913029934678792921129 : Int) * (13269133738876084547109187006225219479953751808433581213640342938642020136272941620469751571492824929 : Int) * (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) = (91729918744106706042343709879529008671108146225774942028585436854643395915607749477268208448673785330796977602820102024841 : Int) * 4476942346950994335555625 * 39770513760382787604223323570788453429117625189163191122054273584349801258890520489057168426513671875 := rfl
  have hBridge23 : ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH1) = N3.frac (91729918744106706042343709879529008671108146225774942028585436854643395915607749477268208448673785330796977602820102024841) (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 + (91729918744106706042343709879529008671108146225774942028585436854643395915607749477268208448673785330796977602820102024841 : Int) * 1) * (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) = (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716 : Int) * 1 * 178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH1)) = N3.frac (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716) (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716 : Int) * 178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 = (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716 : Int) * 178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P06LogY ^ 2) * q11EdgeS004G003082P06LogH1)) = q11EdgeS004G003082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 0 5 q11EdgeS004G003082P06LogH1 q11EdgeS004G003082P06LogH0 q11EdgeS004G003082P06LogH1_exact hBridge32
theorem q11EdgeS004G003082P06LogP0_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P06LogP0 := by
  have hBridge1 : q11EdgeS004G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P06LogP1_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P06LogP1 := by
  have hBridge1 : q11EdgeS004G003082P06LogP1 = N3.frac (6913029934678792921129) (4476942346950994335555625) := rfl
  have hBridge2 : q11EdgeS004G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt4 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge8 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge10 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6913029934678792921129 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 1 * 4476942346950994335555625 := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogP0 * (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6913029934678792921129 : Int) * 4476942346950994335555625 = (6913029934678792921129 : Int) * 4476942346950994335555625 := rfl
  have hBridge19 : (q11EdgeS004G003082P06LogP0 * (q11EdgeS004G003082P06LogY ^ 2)) = q11EdgeS004G003082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 0 q11EdgeS004G003082P06LogP0 q11EdgeS004G003082P06LogP1 q11EdgeS004G003082P06LogP0_exact hBridge19
theorem q11EdgeS004G003082P06LogP2_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P06LogP2 := by
  have hBridge1 : q11EdgeS004G003082P06LogP2 = N3.frac (47789982877765075921964915980746840814634641) (20043012777923077340214612228251384680077469140625) := rfl
  have hBridge2 : q11EdgeS004G003082P06LogP1 = N3.frac (6913029934678792921129) (4476942346950994335555625) := rfl
  have hBridge3 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt4 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge8 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge10 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge9.trans hBridge8
  have hInt11 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20043012777923077340214612228251384680077469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6913029934678792921129 : Int) * (6913029934678792921129 : Int) * (20043012777923077340214612228251384680077469140625 : Int) = (47789982877765075921964915980746840814634641 : Int) * 4476942346950994335555625 * 4476942346950994335555625 := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogP1 * (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (47789982877765075921964915980746840814634641) (20043012777923077340214612228251384680077469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20043012777923077340214612228251384680077469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20043012777923077340214612228251384680077469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47789982877765075921964915980746840814634641 : Int) * 20043012777923077340214612228251384680077469140625 = (47789982877765075921964915980746840814634641 : Int) * 20043012777923077340214612228251384680077469140625 := rfl
  have hBridge19 : (q11EdgeS004G003082P06LogP1 * (q11EdgeS004G003082P06LogY ^ 2)) = q11EdgeS004G003082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 1 q11EdgeS004G003082P06LogP1 q11EdgeS004G003082P06LogP2 q11EdgeS004G003082P06LogP1_exact hBridge19
theorem q11EdgeS004G003082P06LogP3_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P06LogP3 := by
  have hBridge1 : q11EdgeS004G003082P06LogP3 = N3.frac (330373582211776934946629161900786906399526420505947903977264229689) (89731412665963710494313704803672515367820021862153927532989737150634765625) := rfl
  have hBridge2 : q11EdgeS004G003082P06LogP2 = N3.frac (47789982877765075921964915980746840814634641) (20043012777923077340214612228251384680077469140625) := rfl
  have hBridge3 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt4 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge8 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge10 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge9.trans hBridge8
  have hInt11 : (20043012777923077340214612228251384680077469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89731412665963710494313704803672515367820021862153927532989737150634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47789982877765075921964915980746840814634641 : Int) * (6913029934678792921129 : Int) * (89731412665963710494313704803672515367820021862153927532989737150634765625 : Int) = (330373582211776934946629161900786906399526420505947903977264229689 : Int) * 20043012777923077340214612228251384680077469140625 * 4476942346950994335555625 := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogP2 * (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (330373582211776934946629161900786906399526420505947903977264229689) (89731412665963710494313704803672515367820021862153927532989737150634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89731412665963710494313704803672515367820021862153927532989737150634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89731412665963710494313704803672515367820021862153927532989737150634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330373582211776934946629161900786906399526420505947903977264229689 : Int) * 89731412665963710494313704803672515367820021862153927532989737150634765625 = (330373582211776934946629161900786906399526420505947903977264229689 : Int) * 89731412665963710494313704803672515367820021862153927532989737150634765625 := rfl
  have hBridge19 : (q11EdgeS004G003082P06LogP2 * (q11EdgeS004G003082P06LogY ^ 2)) = q11EdgeS004G003082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 2 q11EdgeS004G003082P06LogP2 q11EdgeS004G003082P06LogP3 q11EdgeS004G003082P06LogP2_exact hBridge19
theorem q11EdgeS004G003082P06LogP4_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P06LogP4 := by
  have hBridge1 : q11EdgeS004G003082P06LogP4 = N3.frac (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881) (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625) := rfl
  have hBridge2 : q11EdgeS004G003082P06LogP3 = N3.frac (330373582211776934946629161900786906399526420505947903977264229689) (89731412665963710494313704803672515367820021862153927532989737150634765625) := rfl
  have hBridge3 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt4 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge8 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge10 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge9.trans hBridge8
  have hInt11 : (89731412665963710494313704803672515367820021862153927532989737150634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330373582211776934946629161900786906399526420505947903977264229689 : Int) * (6913029934678792921129 : Int) * (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 : Int) = (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881 : Int) * 89731412665963710494313704803672515367820021862153927532989737150634765625 * 4476942346950994335555625 := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogP3 * (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881) (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881 : Int) * 401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 = (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881 : Int) * 401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 := rfl
  have hBridge19 : (q11EdgeS004G003082P06LogP3 * (q11EdgeS004G003082P06LogY ^ 2)) = q11EdgeS004G003082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 3 q11EdgeS004G003082P06LogP3 q11EdgeS004G003082P06LogP4 q11EdgeS004G003082P06LogP3_exact hBridge19
theorem q11EdgeS004G003082P06LogP5_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P06LogP5 := by
  have hBridge1 : q11EdgeS004G003082P06LogP5 = N3.frac (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649) (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625) := rfl
  have hBridge2 : q11EdgeS004G003082P06LogP4 = N3.frac (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881) (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625) := rfl
  have hBridge3 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt4 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge8 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge10 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge9.trans hBridge8
  have hInt11 : (401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2283882463457079127550201986995640834613714526660178928156830859127330494198478317198881 : Int) * (6913029934678792921129 : Int) * (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 : Int) = (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649 : Int) * 401722361215987753578013369401903569991087123122860516384386601862119204635257782717749176025390625 * 4476942346950994335555625 := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogP4 * (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649) (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649 : Int) * 1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 = (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649 : Int) * 1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 := rfl
  have hBridge19 : (q11EdgeS004G003082P06LogP4 * (q11EdgeS004G003082P06LogY ^ 2)) = q11EdgeS004G003082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 4 q11EdgeS004G003082P06LogP4 q11EdgeS004G003082P06LogP5 q11EdgeS004G003082P06LogP4_exact hBridge19
theorem q11EdgeS004G003082P06LogP6_exact : (q11EdgeS004G003082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P06LogP6 := by
  have hBridge1 : q11EdgeS004G003082P06LogP6 = N3.frac (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721) (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625) := rfl
  have hBridge2 : q11EdgeS004G003082P06LogP5 = N3.frac (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649) (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625) := rfl
  have hBridge3 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hInt4 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge8 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge10 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge9.trans hBridge8
  have hInt11 : (1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15788547837166732381846477760751040205544102962449216834021171578687560270607305301962595668742050674840056649 : Int) * (6913029934678792921129 : Int) * (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 : Int) = (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721 : Int) * 1798487850644999316193256120062222675938929095735782532110272833973429635768275672437634127659384736127519936466217041015625 * 4476942346950994335555625 := rfl
  have hBridge15 : (q11EdgeS004G003082P06LogP5 * (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721) (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721 : Int) * 8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 = (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721 : Int) * 8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 := rfl
  have hBridge19 : (q11EdgeS004G003082P06LogP5 * (q11EdgeS004G003082P06LogY ^ 2)) = q11EdgeS004G003082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06LogY ^ 2) 5 q11EdgeS004G003082P06LogP5 q11EdgeS004G003082P06LogP6 q11EdgeS004G003082P06LogP5_exact hBridge19
def q11EdgeS004G003082P06LogPositive : QI := ⟨((168916754689 : Rat) / 274877906944), ((337833509379 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082P06LogPositive_exact : logPos q11EdgeS004G003082P06LogArgument q11EdgeS004G003082P06LogK = q11EdgeS004G003082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P06LogArgument q11EdgeS004G003082P06LogK q11EdgeS004G003082P06LogDown q11EdgeS004G003082P06LogUp q11EdgeS004G003082P06LogY q11EdgeS004G003082P06LogH0 q11EdgeS004G003082P06LogP6 q11EdgeS004G003082P06LogPositive
    q11EdgeS004G003082P06LogDown_exact q11EdgeS004G003082P06LogUp_exact q11EdgeS004G003082P06LogY_exact q11EdgeS004G003082P06LogH0_exact q11EdgeS004G003082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P06LogDown = N3.frac (1016366995149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P06LogUp = N3.frac (508183497575) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082P06LogY = N3.frac (-83144632627) (2115878622925) := rfl
  have hBridge7 : q11EdgeS004G003082P06LogH0 = N3.frac (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716) (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875) := rfl
  have hBridge8 : q11EdgeS004G003082P06LogP6 = N3.frac (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721) (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1016366995149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016366995148 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2115878622925 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115878622924 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-83144632627 : Int) * 1 < (0 : Int) * 2115878622925 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83144632626 rfl
  have hBridge16 : q11EdgeS004G003082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082P06LogY) = N3.frac (83144632627) (2115878622925) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-83144632627) (2115878622925))
  have hInt18 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-83144632627 : Int) * (178142027132599039009174699596039573926625088624068245620945596000224177336974899320803046846727762661955270687758307162571716 : Int) * (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) = (-14811553401369013314111072480375795678282850847609471192329923075792199834326077187548481148693450603609918570840006075199448091360977932 : Int) * 2115878622925 * 178050297213854932303132355886160044917953980477842470678917010563369533941059291571325778638279088876624473710155487060546875 := rfl
  have hBridge22 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0) = N3.frac (-14811553401369013314111072480375795678282850847609471192329923075792199834326077187548481148693450603609918570840006075199448091360977932) (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14811553401369013314111072480375795678282850847609471192329923075792199834326077187548481148693450603609918570840006075199448091360977932 : Int) * (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) = (-29623106802738026628222144960751591356565701695218942384659846151584399668652154375096962297386901207219837141680012150398896182721955864 : Int) * 1 * 376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) = N3.frac (-29623106802738026628222144960751591356565701695218942384659846151584399668652154375096962297386901207219837141680012150398896182721955864) (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17036475807664922021745972952000933240097881031499365131908569900244548685549565513619084210951547804304006735417933010275488177111915100278909504413604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83144632627 : Int) * (109146703823441733211447180261030597752603829902636120159165915204300692787465683427644111291118864170394752091165158963634549036721 : Int) * (17036475807664922021745972952000933240097881031499365131908569900244548685549565513619084210951547804304006735417933010275488177111915100278909504413604736328125 : Int) = (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * 2115878622925 * 8051726419029472610335637101323512933235558522627047695781554515676093805039247068850899648753323256180232215348323610539455999741613864898681640625 := rfl
  have hBridge32 : ((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) = N3.frac (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067) (17036475807664922021745972952000933240097881031499365131908569900244548685549565513619084210951547804304006735417933010275488177111915100278909504413604736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2115878622925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-83144632627 : Int) * (-83144632627 : Int) * (4476942346950994335555625 : Int) = (6913029934678792921129 : Int) * 2115878622925 * 2115878622925 := rfl
  have hBridge37 : (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) = N3.frac (6913029934678792921129) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082P06LogY ^ 2) = (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogY) := pow_two q11EdgeS004G003082P06LogY
  have hBridge39 : (q11EdgeS004G003082P06LogY ^ 2) = N3.frac (6913029934678792921129) (4476942346950994335555625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4476942346950994335555625 - (6913029934678792921129 : Int) * 1) * (4476942346950994335555625 : Int) = (4470029317016315542634496 : Int) * 1 * 4476942346950994335555625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2)) = N3.frac (4470029317016315542634496) (4476942346950994335555625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17036475807664922021745972952000933240097881031499365131908569900244548685549565513619084210951547804304006735417933010275488177111915100278909504413604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4476942346950994335555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17010169088008362671813058635337083173146087373693920638179961633913946366014908640471402665099900916830933228818937705723340100219353169920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4470029317016315542634496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * 4476942346950994335555625 * (17010169088008362671813058635337083173146087373693920638179961633913946366014908640471402665099900916830933228818937705723340100219353169920000000000000000000000 : Int) = (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * 17036475807664922021745972952000933240097881031499365131908569900244548685549565513619084210951547804304006735417933010275488177111915100278909504413604736328125 * (4470029317016315542634496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))) = N3.frac (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067) (17010169088008362671813058635337083173146087373693920638179961633913946366014908640471402665099900916830933228818937705723340100219353169920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17010169088008362671813058635337083173146087373693920638179961633913946366014908640471402665099900916830933228818937705723340100219353169920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * (8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 : Int) = (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * 1 * 17010169088008362671813058635337083173146087373693920638179961633913946366014908640471402665099900916830933228818937705723340100219353169920000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2)))) = N3.frac (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067) (8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G003082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G003082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((508183497575 : Int) * 1099511627776 - (1016366995149 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G003082P06LogUp - q11EdgeS004G003082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1016366995149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1016366995149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1016366995149 : Int) = (1 : Int) * 1099511627776 * (1016366995149 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082P06LogUp - q11EdgeS004G003082P06LogDown) / q11EdgeS004G003082P06LogDown) = N3.frac (1) (1016366995149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5103050726402508801543917590601124951943826212108176191453988490174183909804472592141420799529970275049279968645681311717002030065805950976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29623106802738026628222144960751591356565701695218942384659846151584399668652154375096962297386901207219837141680012150398896182721955864 : Int) * 8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 - (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * 376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375) * (5103050726402508801543917590601124951943826212108176191453988490174183909804472592141420799529970275049279968645681311717002030065805950976000000000000000000000 : Int) = (-401261078391952829568874368216530693385340779938537365043955364037859853277345039462384644526652541173153845743061644844292927304273856491895842028740834483957 : Int) * 376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 * 8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) = N3.frac (-401261078391952829568874368216530693385340779938537365043955364037859853277345039462384644526652541173153845743061644844292927304273856491895842028740834483957) (5103050726402508801543917590601124951943826212108176191453988490174183909804472592141420799529970275049279968645681311717002030065805950976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5103050726402508801543917590601124951943826212108176191453988490174183909804472592141420799529970275049279968645681311717002030065805950976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1020610145280501760308783518120224990388765242421635238290797698034836781960894518428284159905994055009855993729136262343400406013161190195200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-401261078391952829568874368216530693385340779938537365043955364037859853277345039462384644526652541173153845743061644844292927304273856491895842028740834483957 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5103050726402508801543917590601124951943826212108176191453988490174183909804472592141420799529970275049279968645681311717002030065805950976000000000000000000000) * (1020610145280501760308783518120224990388765242421635238290797698034836781960894518428284159905994055009855993729136262343400406013161190195200000000000000000000 : Int) = (627180828973665401822514231605321670893130783927758368189460929415617929770867912553731913887603118535177531876292488503482813684053176423830331148399083731407 : Int) * 5103050726402508801543917590601124951943826212108176191453988490174183909804472592141420799529970275049279968645681311717002030065805950976000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogK : Rat) * L2.lo)) = N3.frac (627180828973665401822514231605321670893130783927758368189460929415617929770867912553731913887603118535177531876292488503482813684053176423830331148399083731407) (1020610145280501760308783518120224990388765242421635238290797698034836781960894518428284159905994055009855993729136262343400406013161190195200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29623106802738026628222144960751591356565701695218942384659846151584399668652154375096962297386901207219837141680012150398896182721955864 : Int) * 8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 + (9074962591848039178605920713818435014546457269927877389494478786401814752255422838960951769399980609236984792188667154413450632342984277696067 : Int) * 376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375) * (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) = (-2006305391959764093394596289994418395291179616782076737941033200622034929419852478901034709100725672100058612315424568799555883389366355978775416085798506243383 : Int) * 376732817680238338392270787836419333907156612821979660335186614141180007923107581965712847921715340264095876656196657549302577972412109375 * 8505084544004181335906529317668541586573043686846960319089980816956973183007454320235701332549950458415466614409468852861670050109676584960000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) = N3.frac (-2006305391959764093394596289994418395291179616782076737941033200622034929419852478901034709100725672100058612315424568799555883389366355978775416085798506243383) (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1016366995149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2006305391959764093394596289994418395291179616782076737941033200622034929419852478901034709100725672100058612315424568799555883389366355978775416085798506243383 : Int) * 1016366995149 + (1 : Int) * 25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000) * (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) = (-2006305391934659722873127327102701597185058685688769135673175173395010407245119457641339885192150625115900917018946643280090155700929742858775416085798506243383 : Int) * 25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 * 1016366995149 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogUp - q11EdgeS004G003082P06LogDown) / q11EdgeS004G003082P06LogDown)) = N3.frac (-2006305391934659722873127327102701597185058685688769135673175173395010407245119457641339885192150625115900917018946643280090155700929742858775416085798506243383) (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2006305391934659722873127327102701597185058685688769135673175173395010407245119457641339885192150625115900917018946643280090155700929742858775416085798506243383 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000) * (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Int) = (15679520724366739470559615557745006186077634400150882519042844013245277984370573495964752104180212407090013712601323644903691222764997356755047082918211789216457 : Int) * 25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogUp - q11EdgeS004G003082P06LogDown) / q11EdgeS004G003082P06LogDown)) + ((q11EdgeS004G003082P06LogK : Rat) * L2.hi)) = N3.frac (15679520724366739470559615557745006186077634400150882519042844013245277984370573495964752104180212407090013712601323644903691222764997356755047082918211789216457) (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1020610145280501760308783518120224990388765242421635238290797698034836781960894518428284159905994055009855993729136262343400406013161190195200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (675667018756 : Int) * 1020610145280501760308783518120224990388765242421635238290797698034836781960894518428284159905994055009855993729136262343400406013161190195200000000000000000000 ≤ (627180828973665401822514231605321670893130783927758368189460929415617929770867912553731913887603118535177531876292488503482813684053176423830331148399083731407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 931241631399890148011371503848623190284638788380786849414222100687830194819940589977376804498059310601152145888096076481238304637512176646191969986230544760832 rfl
  have hInt115 : (627180828973665401822514231605321670893130783927758368189460929415617929770867912553731913887603118535177531876292488503482813684053176423830331148399083731407 : Int) * 1099511627776 < ((675667018756 : Int)+1) * 1020610145280501760308783518120224990388765242421635238290797698034836781960894518428284159905994055009855993729136262343400406013161190195200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89368513880611612297412014271601800104126454040848388876575597347006587140953928450907355407934744408703847841040185862162101375649013549008030013769455239167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogK : Rat) * L2.lo))) = N3.frac (675667018756) 1099511627776 := root129_rdn_cert (675667018756 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((675667018758 : Int)-1) * 25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 < (15679520724366739470559615557745006186077634400150882519042844013245277984370573495964752104180212407090013712601323644903691222764997356755047082918211789216457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25368394345552545305223176537759603683093462194726417022859951025774655758298662824274664692100652125112770485575070471826134129963135158763488636500039677509631 rfl
  have hInt119 : (15679520724366739470559615557745006186077634400150882519042844013245277984370573495964752104180212407090013712601323644903691222764997356755047082918211789216457 : Int) * 1099511627776 ≤ (675667018758 : Int) * 25515253632012544007719587953005624759719131060540880957269942450870919549022362960707103997649851375246399843228406558585010150329029754880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146859286459998702496411415246021076625668865814463934409991425096263790723700136432439305549199250133629357653336086758876020365894596116511363499960322490368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogUp - q11EdgeS004G003082P06LogDown) / q11EdgeS004G003082P06LogDown)) + ((q11EdgeS004G003082P06LogK : Rat) * L2.hi))) = N3.frac (675667018758) 1099511627776 := root129_rup_cert (675667018758 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082P06LogPositive.lo = N3.frac (168916754689) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G003082P06LogPositive.hi = N3.frac (337833509379) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (675667018756 : Int) * 274877906944 = (168916754689 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogK : Rat) * L2.lo))) = q11EdgeS004G003082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (675667018758 : Int) * 549755813888 = (337833509379 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082P06LogY * q11EdgeS004G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P06LogY) * q11EdgeS004G003082P06LogP6) / ((1 : Rat) - (q11EdgeS004G003082P06LogY ^ 2))))) + ((q11EdgeS004G003082P06LogUp - q11EdgeS004G003082P06LogDown) / q11EdgeS004G003082P06LogDown)) + ((q11EdgeS004G003082P06LogK : Rat) * L2.hi))) = q11EdgeS004G003082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082P06LogValue : QI := ⟨((168916754689 : Rat) / 274877906944), ((337833509379 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082P06LogValue_exact : logI q11EdgeS004G003082P06LogArgument = q11EdgeS004G003082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P06LogArgument q11EdgeS004G003082P06LogK q11EdgeS004G003082P06LogPositive q11EdgeS004G003082P06LogValue q11EdgeS004G003082P06LogK_exact q11EdgeS004G003082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P06LogArgument = N3.frac (85422064916483111706164520772196369055681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (85422064916483111706164520772196369055681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85422064916483111706164520772196369055680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P06LogPositive.lo = N3.frac (168916754689) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G003082P06LogPositive.hi = N3.frac (337833509379) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G003082P06LogValue.lo = N3.frac (168916754689) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G003082P06LogValue.hi = N3.frac (337833509379) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168916754689 : Int) * 274877906944 = (168916754689 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G003082P06LogPositive.lo = q11EdgeS004G003082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (337833509379 : Int) * 549755813888 = (337833509379 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G003082P06LogPositive.hi = q11EdgeS004G003082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P06AtanMagnitude : Rat := ((88026799554662211403 : Rat) / 41744737470000000000)
def q11EdgeS004G003082P06AtanReduced : Rat := ((41744737470000000000 : Rat) / 88026799554662211403)
def q11EdgeS004G003082P06AtanRatio : Rat := ((-4537324614662211403 : Rat) / 217798336579324422806)
def q11EdgeS004G003082P06AtanDown : Rat := ((-22905781795 : Rat) / 1099511627776)
def q11EdgeS004G003082P06AtanUp : Rat := ((-11452890897 : Rat) / 549755813888)
def q11EdgeS004G003082P06AtanIndex : Nat := 2
theorem q11EdgeS004G003082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P06AtanArgument = q11EdgeS004G003082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P06AtanArgument = N3.frac (88026799554662211403) (41744737470000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt5 : (0 : Int) * 41744737470000000000 ≤ (88026799554662211403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88026799554662211403 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P06AtanMagnitude = N3.frac (88026799554662211403) (41744737470000000000) := rfl
  have hInt8 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88026799554662211403 : Int) * 41744737470000000000 = (88026799554662211403 : Int) * 41744737470000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P06AtanArgument = q11EdgeS004G003082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P06AtanMagnitude = q11EdgeS004G003082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P06AtanMagnitude = N3.frac (88026799554662211403) (41744737470000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt5 : (1 : Int) * 41744737470000000000 < (88026799554662211403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46282062084662211402 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (41744737470000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 41744737470000000000 * (88026799554662211403 : Int) = (41744737470000000000 : Int) * 1 * (88026799554662211403 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P06AtanMagnitude) = N3.frac (41744737470000000000) (88026799554662211403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P06AtanReduced = N3.frac (41744737470000000000) (88026799554662211403) := rfl
  have hInt14 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (41744737470000000000 : Int) * 88026799554662211403 = (41744737470000000000 : Int) * 88026799554662211403 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P06AtanMagnitude) = q11EdgeS004G003082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P06AtanIndex_exact : atIdx q11EdgeS004G003082P06AtanReduced = q11EdgeS004G003082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P06AtanReduced = N3.frac (41744737470000000000) (88026799554662211403) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (88026799554662211403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88026799554662211402 rfl
  have hInt12 : (1 : Int) * 88026799554662211403 ≤ (41744737470000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245931100205337788597 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (88026799554662211403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88026799554662211402 rfl
  have hInt24 : (3 : Int) * 88026799554662211403 ≤ (41744737470000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69877501096013365791 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (88026799554662211403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88026799554662211402 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (41744737470000000000 : Int) * 8 < (5 : Int) * 88026799554662211403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106176098013311057014 rfl
  have hBridge37 : q11EdgeS004G003082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G003082P06AtanIndex]
theorem q11EdgeS004G003082P06AtanRatio_exact : (q11EdgeS004G003082P06AtanReduced - (q11EdgeS004G003082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P06AtanReduced * ((q11EdgeS004G003082P06AtanIndex : Rat) / 4)) = q11EdgeS004G003082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P06AtanReduced = N3.frac (41744737470000000000) (88026799554662211403) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G003082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G003082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176053599109324422806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((41744737470000000000 : Int) * 2 - (1 : Int) * 88026799554662211403) * (176053599109324422806 : Int) = (-4537324614662211403 : Int) * 88026799554662211403 * 2 := rfl
  have hBridge16 : (q11EdgeS004G003082P06AtanReduced - ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4537324614662211403) (176053599109324422806) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41744737470000000000 : Int) * (1 : Int) * (88026799554662211403 : Int) = (20872368735000000000 : Int) * 88026799554662211403 * 2 := rfl
  have hBridge22 : (q11EdgeS004G003082P06AtanReduced * ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (20872368735000000000) (88026799554662211403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 88026799554662211403 + (20872368735000000000 : Int) * 1) * (88026799554662211403 : Int) = (108899168289662211403 : Int) * 1 * 88026799554662211403 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P06AtanReduced * ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (108899168289662211403) (88026799554662211403) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (176053599109324422806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (88026799554662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217798336579324422806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108899168289662211403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4537324614662211403 : Int) * 88026799554662211403 * (217798336579324422806 : Int) = (-4537324614662211403 : Int) * 176053599109324422806 * (108899168289662211403 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P06AtanReduced - ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P06AtanReduced * ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4537324614662211403) (217798336579324422806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P06AtanRatio = N3.frac (-4537324614662211403) (217798336579324422806) := rfl
  have hInt35 : (217798336579324422806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (217798336579324422806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4537324614662211403 : Int) * 217798336579324422806 = (-4537324614662211403 : Int) * 217798336579324422806 := rfl
  have hBridge38 : ((q11EdgeS004G003082P06AtanReduced - ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P06AtanReduced * ((q11EdgeS004G003082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P06AtanDown_exact : rdn q11EdgeS004G003082P06AtanRatio = q11EdgeS004G003082P06AtanDown := by
  have hBridge1 : q11EdgeS004G003082P06AtanRatio = N3.frac (-4537324614662211403) (217798336579324422806) := rfl
  have hInt2 : 0 < (217798336579324422806 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-22905781795 : Int) * 217798336579324422806 ≤ (-4537324614662211403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184611921200198887042 rfl
  have hInt4 : (-4537324614662211403 : Int) * 1099511627776 < ((-22905781795 : Int)+1) * 217798336579324422806 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33186415379125535763 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P06AtanRatio) = N3.frac (-22905781795) 1099511627776 := root129_rdn_cert (-22905781795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22905781795 : Int) * 1099511627776 = (-22905781795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P06AtanRatio) = q11EdgeS004G003082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P06AtanUp_exact : rup q11EdgeS004G003082P06AtanRatio = q11EdgeS004G003082P06AtanUp := by
  have hBridge1 : q11EdgeS004G003082P06AtanRatio = N3.frac (-4537324614662211403) (217798336579324422806) := rfl
  have hInt2 : 0 < (217798336579324422806 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-22905781794 : Int)-1) * 217798336579324422806 < (-4537324614662211403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184611921200198887041 rfl
  have hInt4 : (-4537324614662211403 : Int) * 1099511627776 ≤ (-22905781794 : Int) * 217798336579324422806 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33186415379125535764 rfl
  have hBridge5 : (rup q11EdgeS004G003082P06AtanRatio) = N3.frac (-22905781794) 1099511627776 := root129_rup_cert (-22905781794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P06AtanUp = N3.frac (-11452890897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22905781794 : Int) * 549755813888 = (-11452890897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P06AtanRatio) = q11EdgeS004G003082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P06AtanH0 : Rat := ((1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G003082P06AtanH1 : Rat := ((493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G003082P06AtanH2 : Rat := ((1224045571470068874941497824183778955487257554801401586597093738851825464893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G003082P06AtanH3 : Rat := ((144639838880669869753108750591243022547152644761199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G003082P06AtanH4 : Rat := ((13293461942204159540969711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G003082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P06AtanP1 : Rat := ((524674839640153422025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082P06AtanP2 : Rat := ((275283687351420708682328261680317755100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082P06AtanP3 : Rat := ((144434424516656791234838658250713652985286938191405991966265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082P06AtanP4 : Rat := ((75781108521794745871944985730107199993111139021298680478298920431403973203875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082P06AtanP5 : Rat := ((39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082P06AtanP6 : Rat := ((20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082P06AtanH6_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 6 0 = q11EdgeS004G003082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P06AtanH5_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 5 1 = q11EdgeS004G003082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-524674839640153422025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH6)) = q11EdgeS004G003082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P06AtanDown ^ 2) 5 0 q11EdgeS004G003082P06AtanH6 q11EdgeS004G003082P06AtanH5 q11EdgeS004G003082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f612743b5c2f3bb1 : q11EdgeS004G003082P06AtanH4 = N3.frac (13293461942204159540969711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanH4_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 4 2 = q11EdgeS004G003082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH4 = N3.frac (13293461942204159540969711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f612743b5c2f3bb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-524674839640153422025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-524674839640153422025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH5) = N3.frac (-524674839640153422025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-524674839640153422025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293461942204159540969711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH5)) = N3.frac (13293461942204159540969711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293461942204159540969711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293461942204159540969711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH5)) = q11EdgeS004G003082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P06AtanDown ^ 2) 4 1 q11EdgeS004G003082P06AtanH5 q11EdgeS004G003082P06AtanH4 q11EdgeS004G003082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_61e4dabdc94e22d7 : q11EdgeS004G003082P06AtanH3 = N3.frac (144639838880669869753108750591243022547152644761199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanH3_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 3 3 = q11EdgeS004G003082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH3 = N3.frac (144639838880669869753108750591243022547152644761199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61e4dabdc94e22d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P06AtanH4 = N3.frac (13293461942204159540969711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f612743b5c2f3bb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-524674839640153422025 : Int) * (13293461942204159540969711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6974745012788449865149692524142342683525284775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH4) = N3.frac (-6974745012788449865149692524142342683525284775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6974745012788449865149692524142342683525284775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144639838880669869753108750591243022547152644761199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH4)) = N3.frac (144639838880669869753108750591243022547152644761199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144639838880669869753108750591243022547152644761199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144639838880669869753108750591243022547152644761199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH4)) = q11EdgeS004G003082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P06AtanDown ^ 2) 3 2 q11EdgeS004G003082P06AtanH4 q11EdgeS004G003082P06AtanH3 q11EdgeS004G003082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fb93e727ff81b5e : q11EdgeS004G003082P06AtanH2 = N3.frac (1224045571470068874941497824183778955487257554801401586597093738851825464893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanH2_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 2 4 = q11EdgeS004G003082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH2 = N3.frac (1224045571470068874941497824183778955487257554801401586597093738851825464893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fb93e727ff81b5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P06AtanH3 = N3.frac (144639838880669869753108750591243022547152644761199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61e4dabdc94e22d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-524674839640153422025 : Int) * (144639838880669869753108750591243022547152644761199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-75888884270293091945468766212715196237757146680470276235871728792007975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH3) = N3.frac (-75888884270293091945468766212715196237757146680470276235871728792007975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-75888884270293091945468766212715196237757146680470276235871728792007975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224045571470068874941497824183778955487257554801401586597093738851825464893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH3)) = N3.frac (1224045571470068874941497824183778955487257554801401586597093738851825464893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224045571470068874941497824183778955487257554801401586597093738851825464893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224045571470068874941497824183778955487257554801401586597093738851825464893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH3)) = q11EdgeS004G003082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P06AtanDown ^ 2) 2 3 q11EdgeS004G003082P06AtanH3 q11EdgeS004G003082P06AtanH2 q11EdgeS004G003082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2dd3c61bfcd1fd4 : q11EdgeS004G003082P06AtanH1 = N3.frac (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanH1_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 1 5 = q11EdgeS004G003082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH1 = N3.frac (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2dd3c61bfcd1fd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P06AtanH2 = N3.frac (1224045571470068874941497824183778955487257554801401586597093738851825464893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fb93e727ff81b5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-524674839640153422025 : Int) * (1224045571470068874941497824183778955487257554801401586597093738851825464893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-128445182784659668313990561095743226742440584993661425882165182045276700498906538599258090093665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH2) = N3.frac (-128445182784659668313990561095743226742440584993661425882165182045276700498906538599258090093665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-128445182784659668313990561095743226742440584993661425882165182045276700498906538599258090093665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH2)) = N3.frac (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH2)) = q11EdgeS004G003082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P06AtanDown ^ 2) 1 4 q11EdgeS004G003082P06AtanH2 q11EdgeS004G003082P06AtanH1 q11EdgeS004G003082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23b4746716aa1c33 : q11EdgeS004G003082P06AtanH0 = N3.frac (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanH0_exact : hsum (-q11EdgeS004G003082P06AtanDown ^ 2) 0 6 = q11EdgeS004G003082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge8 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (-524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P06AtanH0 = N3.frac (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23b4746716aa1c33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P06AtanH1 = N3.frac (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2dd3c61bfcd1fd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-524674839640153422025 : Int) * (493284560114945569364936023564070795246482304079393128431884446224887479954829060516704983992255391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-258813997475272687289990373984354852210286024625603383177735422740588146708649477612785859800318684699822183646404386775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH1) = N3.frac (-258813997475272687289990373984354852210286024625603383177735422740588146708649477612785859800318684699822183646404386775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-258813997475272687289990373984354852210286024625603383177735422740588146708649477612785859800318684699822183646404386775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH1)) = N3.frac (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P06AtanDown ^ 2)) * q11EdgeS004G003082P06AtanH1)) = q11EdgeS004G003082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P06AtanDown ^ 2) 0 5 q11EdgeS004G003082P06AtanH1 q11EdgeS004G003082P06AtanH0 q11EdgeS004G003082P06AtanH1_exact hBridge33
theorem q11EdgeS004G003082P06AtanP0_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb6870ac44b79058 : q11EdgeS004G003082P06AtanP1 = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanP1_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP1 = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb6870ac44b79058
  have hBridge2 : q11EdgeS004G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge10 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (524674839640153422025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06AtanP0 * (q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524674839640153422025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (524674839640153422025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P06AtanP0 * (q11EdgeS004G003082P06AtanDown ^ 2)) = q11EdgeS004G003082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06AtanDown ^ 2) 0 q11EdgeS004G003082P06AtanP0 q11EdgeS004G003082P06AtanP1 q11EdgeS004G003082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3821fe2c41d47d26 : q11EdgeS004G003082P06AtanP2 = N3.frac (275283687351420708682328261680317755100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanP2_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP2 = N3.frac (275283687351420708682328261680317755100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3821fe2c41d47d26
  have hBridge2 : q11EdgeS004G003082P06AtanP1 = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb6870ac44b79058
  have hBridge3 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge10 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524674839640153422025 : Int) * (524674839640153422025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (275283687351420708682328261680317755100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06AtanP1 * (q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (275283687351420708682328261680317755100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275283687351420708682328261680317755100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (275283687351420708682328261680317755100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P06AtanP1 * (q11EdgeS004G003082P06AtanDown ^ 2)) = q11EdgeS004G003082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06AtanDown ^ 2) 1 q11EdgeS004G003082P06AtanP1 q11EdgeS004G003082P06AtanP2 q11EdgeS004G003082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a368efcd052a4c17 : q11EdgeS004G003082P06AtanP3 = N3.frac (144434424516656791234838658250713652985286938191405991966265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanP3_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP3 = N3.frac (144434424516656791234838658250713652985286938191405991966265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a368efcd052a4c17
  have hBridge2 : q11EdgeS004G003082P06AtanP2 = N3.frac (275283687351420708682328261680317755100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3821fe2c41d47d26
  have hBridge3 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge10 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (275283687351420708682328261680317755100625 : Int) * (524674839640153422025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (144434424516656791234838658250713652985286938191405991966265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06AtanP2 * (q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (144434424516656791234838658250713652985286938191405991966265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144434424516656791234838658250713652985286938191405991966265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (144434424516656791234838658250713652985286938191405991966265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P06AtanP2 * (q11EdgeS004G003082P06AtanDown ^ 2)) = q11EdgeS004G003082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06AtanDown ^ 2) 2 q11EdgeS004G003082P06AtanP2 q11EdgeS004G003082P06AtanP3 q11EdgeS004G003082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe38c028b592972d : q11EdgeS004G003082P06AtanP4 = N3.frac (75781108521794745871944985730107199993111139021298680478298920431403973203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanP4_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP4 = N3.frac (75781108521794745871944985730107199993111139021298680478298920431403973203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe38c028b592972d
  have hBridge2 : q11EdgeS004G003082P06AtanP3 = N3.frac (144434424516656791234838658250713652985286938191405991966265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a368efcd052a4c17
  have hBridge3 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge10 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144434424516656791234838658250713652985286938191405991966265625 : Int) * (524674839640153422025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (75781108521794745871944985730107199993111139021298680478298920431403973203875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06AtanP3 * (q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (75781108521794745871944985730107199993111139021298680478298920431403973203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75781108521794745871944985730107199993111139021298680478298920431403973203875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (75781108521794745871944985730107199993111139021298680478298920431403973203875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P06AtanP3 * (q11EdgeS004G003082P06AtanDown ^ 2)) = q11EdgeS004G003082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06AtanDown ^ 2) 3 q11EdgeS004G003082P06AtanP3 q11EdgeS004G003082P06AtanP4 q11EdgeS004G003082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_570fa951c7d5564c : q11EdgeS004G003082P06AtanP5 = N3.frac (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanP5_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP5 = N3.frac (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_570fa951c7d5564c
  have hBridge2 : q11EdgeS004G003082P06AtanP4 = N3.frac (75781108521794745871944985730107199993111139021298680478298920431403973203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe38c028b592972d
  have hBridge3 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge10 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75781108521794745871944985730107199993111139021298680478298920431403973203875390625 : Int) * (524674839640153422025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06AtanP4 * (q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P06AtanP4 * (q11EdgeS004G003082P06AtanDown ^ 2)) = q11EdgeS004G003082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06AtanDown ^ 2) 4 q11EdgeS004G003082P06AtanP4 q11EdgeS004G003082P06AtanP5 q11EdgeS004G003082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eaa4dcc7d84b379c : q11EdgeS004G003082P06AtanP6 = N3.frac (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanP6_exact : (q11EdgeS004G003082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P06AtanP6 = N3.frac (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eaa4dcc7d84b379c
  have hBridge2 : q11EdgeS004G003082P06AtanP5 = N3.frac (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_570fa951c7d5564c
  have hBridge3 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22905781795 : Int) * (-22905781795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (524674839640153422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P06AtanDown ^ 2) = (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanDown) := pow_two q11EdgeS004G003082P06AtanDown
  have hBridge10 : (q11EdgeS004G003082P06AtanDown ^ 2) = N3.frac (524674839640153422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39760440961425722226483445869392117666794305120787654821493788739020807849730077473876218675277353515625 : Int) * (524674839640153422025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P06AtanP5 * (q11EdgeS004G003082P06AtanDown ^ 2)) = N3.frac (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P06AtanP5 * (q11EdgeS004G003082P06AtanDown ^ 2)) = q11EdgeS004G003082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P06AtanDown ^ 2) 5 q11EdgeS004G003082P06AtanP5 q11EdgeS004G003082P06AtanP6 q11EdgeS004G003082P06AtanP5_exact hBridge19
def q11EdgeS004G003082P06AtanSeries : QI := ⟨((-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435 : Rat) / (693 * 2 ^ 520)), ((-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS004G003082P06AtanShifted : QI := ⟨((502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401 : Rat) / (330448150634765625 * 2 ^ 520)), ((100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS004G003082P06AtanPositive : QI := ⟨((255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877 : Rat) / (66089630126953125 * 2 ^ 520)), ((1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G003082P06AtanValue : QI := ⟨((620112678919 : Rat) / 549755813888), ((77514084865 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_c80eaaf17e0a624e : q11EdgeS004G003082P06AtanSeries.lo = N3.frac (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5664ddc483816d1a : q11EdgeS004G003082P06AtanSeries.hi = N3.frac (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanSeries_exact : atser q11EdgeS004G003082P06AtanRatio = q11EdgeS004G003082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P06AtanRatio q11EdgeS004G003082P06AtanDown q11EdgeS004G003082P06AtanUp q11EdgeS004G003082P06AtanH0 q11EdgeS004G003082P06AtanP6 q11EdgeS004G003082P06AtanSeries
    q11EdgeS004G003082P06AtanDown_exact q11EdgeS004G003082P06AtanUp_exact q11EdgeS004G003082P06AtanH0_exact q11EdgeS004G003082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P06AtanDown = N3.frac (-22905781795) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P06AtanUp = N3.frac (-11452890897) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082P06AtanH0 = N3.frac (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23b4746716aa1c33
  have hBridge7 : q11EdgeS004G003082P06AtanP6 = N3.frac (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eaa4dcc7d84b379c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22905781795 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22905781794 rfl
  have hBridge11 : q11EdgeS004G003082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-22905781795 : Int) * (1789240351516752379944261995824102874058275828406026291008469198659928213910962298400731443963335198500381075993467608522793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-40983949070651827302050199538658101634811232239391300884873165961482822078208585965638831923819426037292740151053681886223578741953435 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanH0) = N3.frac (-40983949070651827302050199538658101634811232239391300884873165961482822078208585965638831923819426037292740151053681886223578741953435) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G003082P06AtanDown) = N3.frac (22905781795) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22905781795) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22905781795 : Int) * (20861302985457828362318580603829004319999573016325971481509025543499494759773644384748222806850167662402640978388008056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (477844454144279074641831607585426514446022574005132675346838616422480707660121041868969817627752371734160119682681023390112156982421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) = N3.frac (477844454144279074641831607585426514446022574005132675346838616422480707660121041868969817627752371734160119682681023390112156982421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (477844454144279074641831607585426514446022574005132675346838616422480707660121041868969817627752371734160119682681023390112156982421875 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (36757265703406082664756277506571270342001736461933282718987585878652362127701618605305370586750182441089239975590847953085550537109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) / (13 : Rat)) = N3.frac (36757265703406082664756277506571270342001736461933282718987585878652362127701618605305370586750182441089239975590847953085550537109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-40983949070651827302050199538658101634811232239391300884873165961482822078208585965638831923819426037292740151053681886223578741953435 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (36757265703406082664756277506571270342001736461933282718987585878652362127701618605305370586750182441089239975590847953085550537109375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanH0) - (((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) / (13 : Rat))) = N3.frac (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-40983949070651827302050199538658101634811232239391300884873165961482822078208585965638831923819426037292740151053681886223578741953435 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (36757265703406082664756277506571270342001736461933282718987585878652362127701618605305370586750182441089239975590847953085550537109375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-49546554221281979978446806546419594710395943530716779490657411931279877753752634039462324610421862059083506331140575287386627700722806650783397555668182117685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanH0) + (((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) / (13 : Rat))) = N3.frac (-49546554221281979978446806546419594710395943530716779490657411931279877753752634039462324610421862059083506331140575287386627700722806650783397555668182117685) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11452890897 : Int) * 1099511627776 - (-22905781795 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G003082P06AtanUp - q11EdgeS004G003082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-49546554221281979978446806546419594710395943530716779490657411931279877753752634039462324610421862059083506331140575287386627700722806650783397555668182117685 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanH0) + (((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P06AtanUp - q11EdgeS004G003082P06AtanDown)) = N3.frac (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G003082P06AtanSeries.lo = N3.frac (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80eaaf17e0a624e
  have hBridge53 : q11EdgeS004G003082P06AtanSeries.hi = N3.frac (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5664ddc483816d1a
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanH0) - (((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) / (13 : Rat))) = q11EdgeS004G003082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G003082P06AtanDown * q11EdgeS004G003082P06AtanH0) + (((-q11EdgeS004G003082P06AtanDown) * q11EdgeS004G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P06AtanUp - q11EdgeS004G003082P06AtanDown)) = q11EdgeS004G003082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ae2f4273f43b98be : q11EdgeS004G003082P06AtanShifted.lo = N3.frac (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_793197ff93b41fcd : q11EdgeS004G003082P06AtanShifted.hi = N3.frac (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanShifted_exact : atanS q11EdgeS004G003082P06AtanReduced = q11EdgeS004G003082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P06AtanReduced q11EdgeS004G003082P06AtanRatio q11EdgeS004G003082P06AtanIndex q11EdgeS004G003082P06AtanSeries q11EdgeS004G003082P06AtanShifted
    q11EdgeS004G003082P06AtanIndex_exact q11EdgeS004G003082P06AtanRatio_exact q11EdgeS004G003082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P06AtanSeries.lo = N3.frac (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80eaaf17e0a624e
  have hBridge9 : q11EdgeS004G003082P06AtanSeries.hi = N3.frac (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5664ddc483816d1a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-49546554221281979978497752116684515540969295731340887271351426338016117283601150833490136784330856502470459574773811040249977387328975566046374128712615711435 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G003082P06AtanSeries.lo) = N3.frac (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-49546554219118608233077823930072147830149279280833000977790586923734481980732251424460227035678489929660506395126815224119492911056261203637650773950923025717 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G003082P06AtanSeries.hi) = N3.frac (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P06AtanShifted.lo = N3.frac (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae2f4273f43b98be
  have hBridge21 : q11EdgeS004G003082P06AtanShifted.hi = N3.frac (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793197ff93b41fcd
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G003082P06AtanSeries.lo) = q11EdgeS004G003082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G003082P06AtanSeries.hi) = q11EdgeS004G003082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_08681f3760f79c77 : q11EdgeS004G003082P06AtanPositive.lo = N3.frac (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04700d800ff85f78 : q11EdgeS004G003082P06AtanPositive.hi = N3.frac (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P06AtanPositive_exact : atanP q11EdgeS004G003082P06AtanMagnitude = q11EdgeS004G003082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P06AtanMagnitude q11EdgeS004G003082P06AtanReduced q11EdgeS004G003082P06AtanShifted q11EdgeS004G003082P06AtanPositive
    q11EdgeS004G003082P06AtanReduced_exact q11EdgeS004G003082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P06AtanMagnitude = N3.frac (88026799554662211403) (41744737470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt7 : (1 : Int) * 41744737470000000000 < (88026799554662211403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46282062084662211402 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P06AtanShifted.lo = N3.frac (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae2f4273f43b98be
  have hBridge24 : q11EdgeS004G003082P06AtanShifted.hi = N3.frac (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793197ff93b41fcd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (100451463574777867162012698905170428223945035174821036456681228238960563392056851442127851727450022900428714587727785214316183604262487207044410162204510755160566563897543387 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P06AtanShifted.hi) = N3.frac (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (502257317872857759773706291721359369981981585959120675178844955956068909915289864339909001382792805544628609743250041613310788985281732261857704247872341248146727348447529401 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P06AtanShifted.lo) = N3.frac (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P06AtanPositive.lo = N3.frac (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08681f3760f79c77
  have hBridge46 : q11EdgeS004G003082P06AtanPositive.hi = N3.frac (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04700d800ff85f78
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P06AtanShifted.hi) = q11EdgeS004G003082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P06AtanShifted.lo) = q11EdgeS004G003082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P06AtanValue_exact : atanI q11EdgeS004G003082P06AtanArgument = q11EdgeS004G003082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P06AtanArgument q11EdgeS004G003082P06AtanMagnitude q11EdgeS004G003082P06AtanPositive q11EdgeS004G003082P06AtanValue
    q11EdgeS004G003082P06AtanMagnitude_exact q11EdgeS004G003082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P06AtanArgument = N3.frac (88026799554662211403) (41744737470000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41744737470000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41744737469999999999 rfl
  have hInt7 : (0 : Int) * 41744737470000000000 ≤ (88026799554662211403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88026799554662211403 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P06AtanPositive.lo = N3.frac (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08681f3760f79c77
  have hBridge10 : q11EdgeS004G003082P06AtanPositive.hi = N3.frac (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04700d800ff85f78
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1240225357838 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201052088267645095890980297808721677169101230466257989996564667027034531514928732258267363111707329321114858979660117087204981883318615189851366244774854374929320960487063552 rfl
  have hInt13 : (255877351478460547145263741523528009574969315808747064433900038325233546672323173982619932083317474814750928889162262391995035095118006568449494022081873000893047585827779877 : Int) * 1099511627776 < ((1240225357838 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25793880859557535700933748181430944079512063324526399914627424782027540575915214395143254286477828769441588230379795833733773995311242548744300717168902425070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P06AtanPositive.lo) = N3.frac (1240225357838) 1099511627776 := root129_rdn_cert (1240225357838 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1240225357840 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1005260448847529053682200525353737710389643400127873622421500629933568498849905514498554320207624057931547474907268924493071950430908525581074950466633234323461545326295384063 rfl
  have hInt17 : (1279386757393334311768347059650312884802388020108473644805276709209671250154390065079056469473315781697604873076154825370509215691871734438635285570525323975586235074227680839 : Int) * 1099511627776 ≤ (1240225357840 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128969396788484104277369704597025395853423068826048327134459829111741861604314218768498766783301732521234761142930640111621828962240763111903384343085549676538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS004G003082P06AtanPositive.hi) = N3.frac (1240225357840) 1099511627776 := root129_rup_cert (1240225357840 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P06AtanValue.lo = N3.frac (620112678919) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082P06AtanValue.hi = N3.frac (77514084865) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240225357838 : Int) * 549755813888 = (620112678919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P06AtanPositive.lo) = q11EdgeS004G003082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1240225357840 : Int) * 68719476736 = (77514084865 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P06AtanPositive.hi) = q11EdgeS004G003082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P06 : EV := ⟨⟨((-106594215465 : Rat) / 549755813888), ((-213188430927 : Rat) / 1099511627776)⟩, ⟨((168916754689 : Rat) / 549755813888), ((337833509379 : Rat) / 1099511627776)⟩, ⟨((620112678919 : Rat) / 549755813888), ((77514084865 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G003082P06AtU_exact : edge q11EdgeS004G003082P06U q11EdgeS004G003082Y = q11EdgeS004G003082P06 := by
  refine q11Edge082_exact q11EdgeS004G003082P06U q11EdgeS004G003082Y q11EdgeS004G003082P06LogArgument q11EdgeS004G003082P06AtanArgument q11EdgeS004G003082P06LogValue q11EdgeS004G003082P06AtanValue q11EdgeS004G003082P06
    q11EdgeS004G003082P06LogArgument_exact q11EdgeS004G003082P06AtanArgument_exact q11EdgeS004G003082P06LogValue_exact q11EdgeS004G003082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P06U = N3.frac (264080398663986634209) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (264080398663986634209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264080398663986634209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P06LogValue.lo = N3.frac (168916754689) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G003082P06LogValue.hi = N3.frac (337833509379) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (168916754689 : Int) * (549755813888 : Int) = (168916754689 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) = N3.frac (168916754689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (337833509379 : Int) * (1099511627776 : Int) = (337833509379 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) = N3.frac (337833509379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P06AtanValue.lo = N3.frac (620112678919) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082P06AtanValue.hi = N3.frac (77514084865) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((168916754689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-380839059199 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) - (1 : Rat)) = N3.frac (-380839059199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (264080398663986634209 : Int) * (-380839059199 : Int) * (118171977271626395475289047040000 : Int) = (-100572130580089526294866109538591 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) - (1 : Rat))) = N3.frac (-100572130580089526294866109538591) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (620112678919 : Int) * (184643714486916242930139136 : Int) = (121342692109181523726234375 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.lo) = N3.frac (121342692109181523726234375) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-100572130580089526294866109538591 : Int) * 184643714486916242930139136 + (121342692109181523726234375 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (-22912807630213351110076109538591 : Int) * 118171977271626395475289047040000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.lo)) = N3.frac (-22912807630213351110076109538591) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((337833509379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-761678118397 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) - (1 : Rat)) = N3.frac (-761678118397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (264080398663986634209 : Int) * (-761678118397 : Int) * (236343954543252790950578094080000 : Int) = (-201144261159914972191068232442973 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) - (1 : Rat))) = N3.frac (-201144261159914972191068232442973) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (23080464310864530366267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (77514084865 : Int) * (23080464310864530366267392 : Int) = (15167836513672150272890625 : Int) * 42990714890630041 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.hi) = N3.frac (15167836513672150272890625) (23080464310864530366267392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (23080464310864530366267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-201144261159914972191068232442973 : Int) * 23080464310864530366267392 + (15167836513672150272890625 : Int) * 236343954543252790950578094080000) * (236343954543252790950578094080000 : Int) = (-45825615259912153396668232442973 : Int) * 236343954543252790950578094080000 * 23080464310864530366267392 := rfl
  have hBridge77 : ((q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.hi)) = N3.frac (-45825615259912153396668232442973) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-213188430930 : Int) * 118171977271626395475289047040000 ≤ (-22912807630213351110076109538591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19418903340923772647090247696384 rfl
  have hInt80 : (-22912807630213351110076109538591 : Int) * 1099511627776 < ((-213188430930 : Int)+1) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98753073930702622828198799343615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.lo))) = N3.frac (-213188430930) 1099511627776 := root129_rdn_cert (-213188430930 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-213188430927 : Int)-1) * 236343954543252790950578094080000 < (-45825615259912153396668232442973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131902312074445803041989383421951 rfl
  have hInt84 : (-45825615259912153396668232442973 : Int) * 1099511627776 ≤ (-213188430927 : Int) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104441642468806987908588710658048 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.hi))) = N3.frac (-213188430927) 1099511627776 := root129_rup_cert (-213188430927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P06.g.lo = N3.frac (-106594215465) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-213188430930 : Int) * 549755813888 = (-106594215465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.lo))) = q11EdgeS004G003082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P06.g.hi = N3.frac (-213188430927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-213188430927 : Int) * 1099511627776 = (-213188430927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P06AtanValue.hi))) = q11EdgeS004G003082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P06.l.lo = N3.frac (168916754689) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (168916754689 : Int) * 549755813888 = (168916754689 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.lo) = q11EdgeS004G003082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P06.l.hi = N3.frac (337833509379) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (337833509379 : Int) * 1099511627776 = (337833509379 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P06LogValue.hi) = q11EdgeS004G003082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P06.a.lo = N3.frac (620112678919) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (620112678919 : Int) * 549755813888 = (620112678919 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082P06AtanValue.lo = q11EdgeS004G003082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P06.a.hi = N3.frac (77514084865) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (77514084865 : Int) * 68719476736 = (77514084865 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G003082P06AtanValue.hi = q11EdgeS004G003082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P06_exact : edge (q11EdgeS004G003082X - pinnedEdge 6) q11EdgeS004G003082Y = q11EdgeS004G003082P06 := by
  rw [q11EdgeS004G003082P06U_exact]
  exact q11EdgeS004G003082P06AtU_exact

end Li2Lean.P0.Q11Data
end
