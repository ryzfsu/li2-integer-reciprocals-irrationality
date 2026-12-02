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
def q11EdgeS004G003082P08U : Rat := ((210342005050699082959 : Rat) / 214953574453150205000)
def q11EdgeS004G003082P08LogArgument : Rat := ((59927367046701316533185182602883564195681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082P08AtanArgument : Rat := ((210342005050699082959 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082P08U_exact : q11EdgeS004G003082X - pinnedEdge 8 = q11EdgeS004G003082P08U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (40 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (210342005050699082959 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 8) = N3.frac (210342005050699082959) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P08U = N3.frac (210342005050699082959) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210342005050699082959 : Int) * 214953574453150205000 = (210342005050699082959 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 8) = q11EdgeS004G003082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P08LogArgument_exact : q11EdgeS004G003082P08U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P08LogArgument := by
  have hBridge1 : q11EdgeS004G003082P08U = N3.frac (210342005050699082959) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (210342005050699082959 : Int) * (210342005050699082959 : Int) * (46205039170185988452510448291542025000000 : Int) = (44243759088748318525085182602883564195681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082P08U * q11EdgeS004G003082P08U) = N3.frac (44243759088748318525085182602883564195681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08U ^ 2) = (q11EdgeS004G003082P08U * q11EdgeS004G003082P08U) := pow_two q11EdgeS004G003082P08U
  have hBridge8 : (q11EdgeS004G003082P08U ^ 2) = N3.frac (44243759088748318525085182602883564195681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((44243759088748318525085182602883564195681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (59927367046701316533185182602883564195681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P08U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P08LogArgument = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59927367046701316533185182602883564195681 : Int) * 46205039170185988452510448291542025000000 = (59927367046701316533185182602883564195681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P08U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P08AtanArgument_exact : q11EdgeS004G003082P08U / q11EdgeS004G003082Y = q11EdgeS004G003082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P08U = N3.frac (210342005050699082959) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (210342005050699082959 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (210342005050699082959 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P08U / q11EdgeS004G003082Y) = N3.frac (210342005050699082959) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P08AtanArgument = N3.frac (210342005050699082959) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210342005050699082959 : Int) * 125234212410000000000 = (210342005050699082959 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P08U / q11EdgeS004G003082Y) = q11EdgeS004G003082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P08LogK : Int := 0
def q11EdgeS004G003082P08LogDown : Rat := ((1426053046879 : Rat) / 1099511627776)
def q11EdgeS004G003082P08LogUp : Rat := ((44564157715 : Rat) / 34359738368)
def q11EdgeS004G003082P08LogY : Rat := ((326541419103 : Rat) / 2525564674655)
theorem q11EdgeS004G003082P08LogK_exact : logRed q11EdgeS004G003082P08LogArgument = q11EdgeS004G003082P08LogK := by
  have hBridge1 : q11EdgeS004G003082P08LogArgument = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8118680178214705626994899819489231005279 : Int) * 59927367046701316533185182602883564195681 + (10529828254936044788078758295482913670828 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P08LogArgument.num = (59927367046701316533185182602883564195681 : Int) ∧ q11EdgeS004G003082P08LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (-8118680178214705626994899819489231005279) (10529828254936044788078758295482913670828) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 59927367046701316533185182602883564195681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (59927367046701316533185182602883564195681 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 59927367046701316533185182602883564195681 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (59927367046701316533185182602883564195681 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (59927367046701316533185182602883564195681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P08LogArgument / pow2z (0 : Int)) = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (59927367046701316533185182602883564195681 : Int) * 3 ≤ (4 : Int) * 46205039170185988452510448291542025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5038055540640004210486245357517407412957 rfl
  have hBridge42 : (q11EdgeS004G003082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt45 : (2 : Int) * 46205039170185988452510448291542025000000 ≤ (59927367046701316533185182602883564195681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87372022799731972694534651225566642587043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 59927367046701316533185182602883564195681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G003082P08LogDown_exact : rdn (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK) = q11EdgeS004G003082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogArgument = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59927367046701316533185182602883564195681 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (59927367046701316533185182602883564195681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK) = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46205039170185988452510448291542025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1426053046879 : Int) * 46205039170185988452510448291542025000000 ≤ (59927367046701316533185182602883564195681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41115702867826263004619423666218523835456 rfl
  have hInt18 : (59927367046701316533185182602883564195681 : Int) * 1099511627776 < ((1426053046879 : Int)+1) * 46205039170185988452510448291542025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089336302359725447891024625323501164543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK)) = N3.frac (1426053046879) 1099511627776 := root129_rdn_cert (1426053046879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P08LogDown = N3.frac (1426053046879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426053046879 : Int) * 1099511627776 = (1426053046879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK)) = q11EdgeS004G003082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P08LogUp_exact : rup (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK) = q11EdgeS004G003082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogArgument = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59927367046701316533185182602883564195681 : Int) * 1 * (46205039170185988452510448291542025000000 : Int) = (59927367046701316533185182602883564195681 : Int) * 46205039170185988452510448291542025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK) = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46205039170185988452510448291542025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1426053046880 : Int)-1) * 46205039170185988452510448291542025000000 < (59927367046701316533185182602883564195681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41115702867826263004619423666218523835455 rfl
  have hInt18 : (59927367046701316533185182602883564195681 : Int) * 1099511627776 ≤ (1426053046880 : Int) * 46205039170185988452510448291542025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5089336302359725447891024625323501164544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK)) = N3.frac (1426053046880) 1099511627776 := root129_rup_cert (1426053046880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P08LogUp = N3.frac (44564157715) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426053046880 : Int) * 34359738368 = (44564157715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P08LogArgument / pow2z q11EdgeS004G003082P08LogK)) = q11EdgeS004G003082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P08LogY_exact : logCoordinate q11EdgeS004G003082P08LogDown = q11EdgeS004G003082P08LogY := by
  have hBridge1 : q11EdgeS004G003082P08LogDown = N3.frac (1426053046879) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1426053046879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (326541419103 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P08LogDown - (1 : Rat)) = N3.frac (326541419103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1426053046879 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2525564674655 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P08LogDown + (1 : Rat)) = N3.frac (2525564674655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326541419103 : Int) * 1099511627776 * (2525564674655 : Int) = (326541419103 : Int) * 1099511627776 * (2525564674655 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P08LogDown - (1 : Rat)) / (q11EdgeS004G003082P08LogDown + (1 : Rat))) = N3.frac (326541419103) (2525564674655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P08LogDown = ((q11EdgeS004G003082P08LogDown - (1 : Rat)) / (q11EdgeS004G003082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P08LogDown = N3.frac (326541419103) (2525564674655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt23 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326541419103 : Int) * 2525564674655 = (326541419103 : Int) * 2525564674655 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P08LogDown = q11EdgeS004G003082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P08LogH0 : Rat := ((817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668 : Rat) / 812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125)
def q11EdgeS004G003082P08LogH1 : Rat := ((128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781 : Rat) / 382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375)
def q11EdgeS004G003082P08LogH2 : Rat := ((4044774444013423823703010395573321229055459470188055781611375345519378786528 : Rat) / 19982125928390656147658213254550035721755271348201220358421234610781675578125)
def q11EdgeS004G003082P08LogH3 : Rat := ((453433147037541761800924296186014015438842813686967 : Rat) / 3132742527822213167398527742294650081528255967698125)
def q11EdgeS004G003082P08LogH4 : Rat := ((71122909870025585832980756 : Rat) / 631469215660656383937533475)
def q11EdgeS004G003082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P08LogP1 : Rat := ((106629298389801093324609 : Rat) / 6378476925865215999369025)
def q11EdgeS004G003082P08LogP2 : Rat := ((11369807275101238033615979946024535100645002881 : Rat) / 40684967893794976199980879770060390669198129450625)
def q11EdgeS004G003082P08LogP3 : Rat := ((1212354572571301197179928384146691570638630425756372980487222673198529 : Rat) / 259508128940138391528028743565584879503315212314301563096379670269891890625)
def q11EdgeS004G003082P08LogP4 : Rat := ((129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161 : Rat) / 1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625)
def q11EdgeS004G003082P08LogP5 : Rat := ((13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049 : Rat) / 10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625)
def q11EdgeS004G003082P08LogP6 : Rat := ((1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841 : Rat) / 67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625)
theorem q11EdgeS004G003082P08LogH6_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 6 0 = q11EdgeS004G003082P08LogH6 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P08LogH5_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 5 1 = q11EdgeS004G003082P08LogH5 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106629298389801093324609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6378476925865215999369025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH6)) = q11EdgeS004G003082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 5 0 q11EdgeS004G003082P08LogH6 q11EdgeS004G003082P08LogH5 q11EdgeS004G003082P08LogH6_exact hBridge32
theorem q11EdgeS004G003082P08LogH4_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 4 2 = q11EdgeS004G003082P08LogH4 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH4 = N3.frac (71122909870025585832980756) (631469215660656383937533475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70163246184517375993059275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106629298389801093324609 : Int) * (1 : Int) * (70163246184517375993059275 : Int) = (106629298389801093324609 : Int) * 6378476925865215999369025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH5) = N3.frac (106629298389801093324609) (70163246184517375993059275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70163246184517375993059275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631469215660656383937533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70163246184517375993059275 + (106629298389801093324609 : Int) * 9) * (631469215660656383937533475 : Int) = (71122909870025585832980756 : Int) * 9 * 70163246184517375993059275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH5)) = N3.frac (71122909870025585832980756) (631469215660656383937533475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631469215660656383937533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631469215660656383937533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71122909870025585832980756 : Int) * 631469215660656383937533475 = (71122909870025585832980756 : Int) * 631469215660656383937533475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH5)) = q11EdgeS004G003082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 4 1 q11EdgeS004G003082P08LogH5 q11EdgeS004G003082P08LogH4 q11EdgeS004G003082P08LogH5_exact hBridge32
theorem q11EdgeS004G003082P08LogH3_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 3 3 = q11EdgeS004G003082P08LogH3 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH3 = N3.frac (453433147037541761800924296186014015438842813686967) (3132742527822213167398527742294650081528255967698125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P08LogH4 = N3.frac (71122909870025585832980756) (631469215660656383937533475) := rfl
  have hInt19 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631469215660656383937533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (447534646831744738199789677470664297361179423956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106629298389801093324609 : Int) * (71122909870025585832980756 : Int) * (447534646831744738199789677470664297361179423956875 : Int) = (842642886542431943019231245049959725380484247156 : Int) * 6378476925865215999369025 * 631469215660656383937533475 := rfl
  have hBridge23 : ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH4) = N3.frac (842642886542431943019231245049959725380484247156) (447534646831744738199789677470664297361179423956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (447534646831744738199789677470664297361179423956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3132742527822213167398527742294650081528255967698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 447534646831744738199789677470664297361179423956875 + (842642886542431943019231245049959725380484247156 : Int) * 7) * (3132742527822213167398527742294650081528255967698125 : Int) = (453433147037541761800924296186014015438842813686967 : Int) * 7 * 447534646831744738199789677470664297361179423956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH4)) = N3.frac (453433147037541761800924296186014015438842813686967) (3132742527822213167398527742294650081528255967698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3132742527822213167398527742294650081528255967698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3132742527822213167398527742294650081528255967698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (453433147037541761800924296186014015438842813686967 : Int) * 3132742527822213167398527742294650081528255967698125 = (453433147037541761800924296186014015438842813686967 : Int) * 3132742527822213167398527742294650081528255967698125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH4)) = q11EdgeS004G003082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 3 2 q11EdgeS004G003082P08LogH4 q11EdgeS004G003082P08LogH3 q11EdgeS004G003082P08LogH4_exact hBridge32
theorem q11EdgeS004G003082P08LogH2_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 2 4 = q11EdgeS004G003082P08LogH2 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH2 = N3.frac (4044774444013423823703010395573321229055459470188055781611375345519378786528) (19982125928390656147658213254550035721755271348201220358421234610781675578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P08LogH3 = N3.frac (453433147037541761800924296186014015438842813686967) (3132742527822213167398527742294650081528255967698125) := rfl
  have hInt19 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3132742527822213167398527742294650081528255967698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106629298389801093324609 : Int) * (453433147037541761800924296186014015438842813686967 : Int) * (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) = (48349258335292594171367744663314084704405200547811709927128423363043670903 : Int) * 6378476925865215999369025 * 3132742527822213167398527742294650081528255967698125 := rfl
  have hBridge23 : ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH3) = N3.frac (48349258335292594171367744663314084704405200547811709927128423363043670903) (19982125928390656147658213254550035721755271348201220358421234610781675578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19982125928390656147658213254550035721755271348201220358421234610781675578125 + (48349258335292594171367744663314084704405200547811709927128423363043670903 : Int) * 5) * (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) = (4044774444013423823703010395573321229055459470188055781611375345519378786528 : Int) * 5 * 19982125928390656147658213254550035721755271348201220358421234610781675578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH3)) = N3.frac (4044774444013423823703010395573321229055459470188055781611375345519378786528) (19982125928390656147658213254550035721755271348201220358421234610781675578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4044774444013423823703010395573321229055459470188055781611375345519378786528 : Int) * 19982125928390656147658213254550035721755271348201220358421234610781675578125 = (4044774444013423823703010395573321229055459470188055781611375345519378786528 : Int) * 19982125928390656147658213254550035721755271348201220358421234610781675578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH3)) = q11EdgeS004G003082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 2 3 q11EdgeS004G003082P08LogH3 q11EdgeS004G003082P08LogH2 q11EdgeS004G003082P08LogH3_exact hBridge32
theorem q11EdgeS004G003082P08LogH1_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 1 5 = q11EdgeS004G003082P08LogH1 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH1 = N3.frac (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781) (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P08LogH2 = N3.frac (4044774444013423823703010395573321229055459470188055781611375345519378786528) (19982125928390656147658213254550035721755271348201220358421234610781675578125) := rfl
  have hInt19 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19982125928390656147658213254550035721755271348201220358421234610781675578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127455529163972857678097534072662508485621841390359624378300809129582795797253586974090032252092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106629298389801093324609 : Int) * (4044774444013423823703010395573321229055459470188055781611375345519378786528 : Int) * (127455529163972857678097534072662508485621841390359624378300809129582795797253586974090032252092578125 : Int) = (431291461110149185425797859615111803755934324596186005917030964282596815533365940547328103620067552 : Int) * 6378476925865215999369025 * 19982125928390656147658213254550035721755271348201220358421234610781675578125 := rfl
  have hBridge23 : ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH2) = N3.frac (431291461110149185425797859615111803755934324596186005917030964282596815533365940547328103620067552) (127455529163972857678097534072662508485621841390359624378300809129582795797253586974090032252092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127455529163972857678097534072662508485621841390359624378300809129582795797253586974090032252092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127455529163972857678097534072662508485621841390359624378300809129582795797253586974090032252092578125 + (431291461110149185425797859615111803755934324596186005917030964282596815533365940547328103620067552 : Int) * 3) * (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 : Int) = (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781 : Int) * 3 * 127455529163972857678097534072662508485621841390359624378300809129582795797253586974090032252092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH2)) = N3.frac (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781) (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781 : Int) * 382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 = (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781 : Int) * 382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH2)) = q11EdgeS004G003082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 1 4 q11EdgeS004G003082P08LogH2 q11EdgeS004G003082P08LogH1 q11EdgeS004G003082P08LogH2_exact hBridge32
theorem q11EdgeS004G003082P08LogH0_exact : hsum (q11EdgeS004G003082P08LogY ^ 2) 0 6 = q11EdgeS004G003082P08LogH0 := by
  have hBridge1 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt2 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge6 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge8 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P08LogH0 = N3.frac (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668) (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P08LogH1 = N3.frac (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781) (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375) := rfl
  have hInt19 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106629298389801093324609 : Int) * (128749403547303305234374927651507843896889644364148182396051902022430586243853684795732016562952780781 : Int) * (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) = (4576152856118106499283748241079872205132606233709349809972891454520907099127646707522093119238983460338931052768910949846543 : Int) * 6378476925865215999369025 * 382366587491918573034292602217987525456865524171078873134902427388748387391760760922270096756277734375 := rfl
  have hBridge23 : ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH1) = N3.frac (4576152856118106499283748241079872205132606233709349809972891454520907099127646707522093119238983460338931052768910949846543) (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 + (4576152856118106499283748241079872205132606233709349809972891454520907099127646707522093119238983460338931052768910949846543 : Int) * 1) * (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) = (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668 : Int) * 1 * 812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH1)) = N3.frac (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668) (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668 : Int) * 812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 = (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668 : Int) * 812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P08LogY ^ 2) * q11EdgeS004G003082P08LogH1)) = q11EdgeS004G003082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 0 5 q11EdgeS004G003082P08LogH1 q11EdgeS004G003082P08LogH0 q11EdgeS004G003082P08LogH1_exact hBridge32
theorem q11EdgeS004G003082P08LogP0_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P08LogP0 := by
  have hBridge1 : q11EdgeS004G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P08LogP1_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P08LogP1 := by
  have hBridge1 : q11EdgeS004G003082P08LogP1 = N3.frac (106629298389801093324609) (6378476925865215999369025) := rfl
  have hBridge2 : q11EdgeS004G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt4 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge8 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge10 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (106629298389801093324609 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 1 * 6378476925865215999369025 := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogP0 * (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106629298389801093324609 : Int) * 6378476925865215999369025 = (106629298389801093324609 : Int) * 6378476925865215999369025 := rfl
  have hBridge19 : (q11EdgeS004G003082P08LogP0 * (q11EdgeS004G003082P08LogY ^ 2)) = q11EdgeS004G003082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 0 q11EdgeS004G003082P08LogP0 q11EdgeS004G003082P08LogP1 q11EdgeS004G003082P08LogP0_exact hBridge19
theorem q11EdgeS004G003082P08LogP2_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P08LogP2 := by
  have hBridge1 : q11EdgeS004G003082P08LogP2 = N3.frac (11369807275101238033615979946024535100645002881) (40684967893794976199980879770060390669198129450625) := rfl
  have hBridge2 : q11EdgeS004G003082P08LogP1 = N3.frac (106629298389801093324609) (6378476925865215999369025) := rfl
  have hBridge3 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt4 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge8 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge10 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge9.trans hBridge8
  have hInt11 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40684967893794976199980879770060390669198129450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106629298389801093324609 : Int) * (106629298389801093324609 : Int) * (40684967893794976199980879770060390669198129450625 : Int) = (11369807275101238033615979946024535100645002881 : Int) * 6378476925865215999369025 * 6378476925865215999369025 := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogP1 * (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (11369807275101238033615979946024535100645002881) (40684967893794976199980879770060390669198129450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40684967893794976199980879770060390669198129450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40684967893794976199980879770060390669198129450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11369807275101238033615979946024535100645002881 : Int) * 40684967893794976199980879770060390669198129450625 = (11369807275101238033615979946024535100645002881 : Int) * 40684967893794976199980879770060390669198129450625 := rfl
  have hBridge19 : (q11EdgeS004G003082P08LogP1 * (q11EdgeS004G003082P08LogY ^ 2)) = q11EdgeS004G003082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 1 q11EdgeS004G003082P08LogP1 q11EdgeS004G003082P08LogP2 q11EdgeS004G003082P08LogP1_exact hBridge19
theorem q11EdgeS004G003082P08LogP3_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P08LogP3 := by
  have hBridge1 : q11EdgeS004G003082P08LogP3 = N3.frac (1212354572571301197179928384146691570638630425756372980487222673198529) (259508128940138391528028743565584879503315212314301563096379670269891890625) := rfl
  have hBridge2 : q11EdgeS004G003082P08LogP2 = N3.frac (11369807275101238033615979946024535100645002881) (40684967893794976199980879770060390669198129450625) := rfl
  have hBridge3 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt4 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge8 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge10 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge9.trans hBridge8
  have hInt11 : (40684967893794976199980879770060390669198129450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (259508128940138391528028743565584879503315212314301563096379670269891890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11369807275101238033615979946024535100645002881 : Int) * (106629298389801093324609 : Int) * (259508128940138391528028743565584879503315212314301563096379670269891890625 : Int) = (1212354572571301197179928384146691570638630425756372980487222673198529 : Int) * 40684967893794976199980879770060390669198129450625 * 6378476925865215999369025 := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogP2 * (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (1212354572571301197179928384146691570638630425756372980487222673198529) (259508128940138391528028743565584879503315212314301563096379670269891890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (259508128940138391528028743565584879503315212314301563096379670269891890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (259508128940138391528028743565584879503315212314301563096379670269891890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1212354572571301197179928384146691570638630425756372980487222673198529 : Int) * 259508128940138391528028743565584879503315212314301563096379670269891890625 = (1212354572571301197179928384146691570638630425756372980487222673198529 : Int) * 259508128940138391528028743565584879503315212314301563096379670269891890625 := rfl
  have hBridge19 : (q11EdgeS004G003082P08LogP2 * (q11EdgeS004G003082P08LogY ^ 2)) = q11EdgeS004G003082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 2 q11EdgeS004G003082P08LogP2 q11EdgeS004G003082P08LogP3 q11EdgeS004G003082P08LogP2_exact hBridge19
theorem q11EdgeS004G003082P08LogP4_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P08LogP4 := by
  have hBridge1 : q11EdgeS004G003082P08LogP4 = N3.frac (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161) (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625) := rfl
  have hBridge2 : q11EdgeS004G003082P08LogP3 = N3.frac (1212354572571301197179928384146691570638630425756372980487222673198529) (259508128940138391528028743565584879503315212314301563096379670269891890625) := rfl
  have hBridge3 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt4 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge8 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge10 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge9.trans hBridge8
  have hInt11 : (259508128940138391528028743565584879503315212314301563096379670269891890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212354572571301197179928384146691570638630425756372980487222673198529 : Int) * (106629298389801093324609 : Int) * (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 : Int) = (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161 : Int) * 259508128940138391528028743565584879503315212314301563096379670269891890625 * 6378476925865215999369025 := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogP3 * (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161) (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161 : Int) * 1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 = (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161 : Int) * 1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 := rfl
  have hBridge19 : (q11EdgeS004G003082P08LogP3 * (q11EdgeS004G003082P08LogY ^ 2)) = q11EdgeS004G003082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 3 q11EdgeS004G003082P08LogP3 q11EdgeS004G003082P08LogP4 q11EdgeS004G003082P08LogP3_exact hBridge19
theorem q11EdgeS004G003082P08LogP5_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P08LogP5 := by
  have hBridge1 : q11EdgeS004G003082P08LogP5 = N3.frac (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049) (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625) := rfl
  have hBridge2 : q11EdgeS004G003082P08LogP4 = N3.frac (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161) (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625) := rfl
  have hBridge3 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt4 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge8 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge10 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge9.trans hBridge8
  have hInt11 : (1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129272517472945039487237575832578163317198193398141421971844974996780109272787274916498300161 : Int) * (106629298389801093324609 : Int) * (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 : Int) = (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049 : Int) * 1655266612519128021793474468476136473839244693381293823094815702981594750613682947715454964312890625 * 6378476925865215999369025 := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogP4 * (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049) (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049 : Int) * 10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 = (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049 : Int) * 10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 := rfl
  have hBridge19 : (q11EdgeS004G003082P08LogP4 * (q11EdgeS004G003082P08LogY ^ 2)) = q11EdgeS004G003082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 4 q11EdgeS004G003082P08LogP4 q11EdgeS004G003082P08LogP5 q11EdgeS004G003082P08LogP4_exact hBridge19
theorem q11EdgeS004G003082P08LogP6_exact : (q11EdgeS004G003082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P08LogP6 := by
  have hBridge1 : q11EdgeS004G003082P08LogP6 = N3.frac (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841) (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625) := rfl
  have hBridge2 : q11EdgeS004G003082P08LogP5 = N3.frac (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049) (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625) := rfl
  have hBridge3 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hInt4 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge8 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge10 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge9.trans hBridge8
  have hInt11 : (10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13784237839223432200885019615678158017764250011325780830032904262710890637281781191600931774233442636769472689962049 : Int) * (106629298389801093324609 : Int) * (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 : Int) = (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841 : Int) * 10558079894108337364503492032421482413700399778763848602303186144632298009734178416827167513268577816079510903892673837890625 * 6378476925865215999369025 := rfl
  have hBridge15 : (q11EdgeS004G003082P08LogP5 * (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841) (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841 : Int) * 67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 = (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841 : Int) * 67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 := rfl
  have hBridge19 : (q11EdgeS004G003082P08LogP5 * (q11EdgeS004G003082P08LogY ^ 2)) = q11EdgeS004G003082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08LogY ^ 2) 5 q11EdgeS004G003082P08LogP5 q11EdgeS004G003082P08LogP6 q11EdgeS004G003082P08LogP5_exact hBridge19
def q11EdgeS004G003082P08LogPositive : QI := ⟨((142960928795 : Rat) / 549755813888), ((71480464401 : Rat) / 274877906944)⟩
theorem q11EdgeS004G003082P08LogPositive_exact : logPos q11EdgeS004G003082P08LogArgument q11EdgeS004G003082P08LogK = q11EdgeS004G003082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P08LogArgument q11EdgeS004G003082P08LogK q11EdgeS004G003082P08LogDown q11EdgeS004G003082P08LogUp q11EdgeS004G003082P08LogY q11EdgeS004G003082P08LogH0 q11EdgeS004G003082P08LogP6 q11EdgeS004G003082P08LogPositive
    q11EdgeS004G003082P08LogDown_exact q11EdgeS004G003082P08LogUp_exact q11EdgeS004G003082P08LogY_exact q11EdgeS004G003082P08LogH0_exact q11EdgeS004G003082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P08LogDown = N3.frac (1426053046879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P08LogUp = N3.frac (44564157715) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G003082P08LogY = N3.frac (326541419103) (2525564674655) := rfl
  have hBridge7 : q11EdgeS004G003082P08LogH0 = N3.frac (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668) (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125) := rfl
  have hBridge8 : q11EdgeS004G003082P08LogP6 = N3.frac (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841) (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1426053046879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426053046878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2525564674655 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2525564674654 rfl
  have hInt15 : (0 : Int) * 2525564674655 ≤ (326541419103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326541419103 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G003082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326541419103 : Int) * (817548304702460083566052634737534018060063389198525692187318224591207853848659384803213991640919475298461270652504796467424668 : Int) * (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) = (266963383602793163862870796183186472196070730199022381322252253157867484652580255707720449225811025067709697791153483019987032400468632804 : Int) * 2525564674655 * 812972151846341977066768886496454145854930782964816342377345333136686946749531738095691898521680491838122339599735885517578125 := rfl
  have hBridge21 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0) = N3.frac (266963383602793163862870796183186472196070730199022381322252253157867484652580255707720449225811025067709697791153483019987032400468632804) (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (266963383602793163862870796183186472196070730199022381322252253157867484652580255707720449225811025067709697791153483019987032400468632804 : Int) * (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) = (533926767205586327725741592366372944392141460398044762644504506315734969305160511415440898451622050135419395582306966039974064800937265608 : Int) * 1 * 2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) = N3.frac (533926767205586327725741592366372944392141460398044762644504506315734969305160511415440898451622050135419395582306966039974064800937265608) (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (170082811904469854005537073157081000399108044209204688140817708453312456711768201751060651572277855960276320133792893920165237197042381198756250070176136474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326541419103 : Int) * (1469803609634542421106704424204847100182144772181049325936753076985793542633344289880235207582693812721009900028510955971560589135447763841 : Int) * (170082811904469854005537073157081000399108044209204688140817708453312456711768201751060651572277855960276320133792893920165237197042381198756250070176136474609375 : Int) = (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * 2525564674655 * 67344468986011492976599792770703022643837298295015373562982706959401659596288807892745922372894766268032718067797721970258176531068820125136962890625 := rfl
  have hBridge31 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) = N3.frac (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623) (170082811904469854005537073157081000399108044209204688140817708453312456711768201751060651572277855960276320133792893920165237197042381198756250070176136474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2525564674655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (326541419103 : Int) * (326541419103 : Int) * (6378476925865215999369025 : Int) = (106629298389801093324609 : Int) * 2525564674655 * 2525564674655 := rfl
  have hBridge36 : (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) = N3.frac (106629298389801093324609) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G003082P08LogY ^ 2) = (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogY) := pow_two q11EdgeS004G003082P08LogY
  have hBridge38 : (q11EdgeS004G003082P08LogY ^ 2) = N3.frac (106629298389801093324609) (6378476925865215999369025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6378476925865215999369025 - (106629298389801093324609 : Int) * 1) * (6378476925865215999369025 : Int) = (6271847627475414906044416 : Int) * 1 * 6378476925865215999369025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2)) = N3.frac (6271847627475414906044416) (6378476925865215999369025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (170082811904469854005537073157081000399108044209204688140817708453312456711768201751060651572277855960276320133792893920165237197042381198756250070176136474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6378476925865215999369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (167239529548458496914092488815737792770505739454622013519936325480086716809332384573964427219506703303002021341122893406617830565838886003196491412275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6271847627475414906044416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * 6378476925865215999369025 * (167239529548458496914092488815737792770505739454622013519936325480086716809332384573964427219506703303002021341122893406617830565838886003196491412275200000000000 : Int) = (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * 170082811904469854005537073157081000399108044209204688140817708453312456711768201751060651572277855960276320133792893920165237197042381198756250070176136474609375 * (6271847627475414906044416 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))) = N3.frac (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623) (167239529548458496914092488815737792770505739454622013519936325480086716809332384573964427219506703303002021341122893406617830565838886003196491412275200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167239529548458496914092488815737792770505739454622013519936325480086716809332384573964427219506703303002021341122893406617830565838886003196491412275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * (83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 : Int) = (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * 1 * 167239529548458496914092488815737792770505739454622013519936325480086716809332384573964427219506703303002021341122893406617830565838886003196491412275200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2)))) = N3.frac (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623) (83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G003082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G003082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G003082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G003082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((44564157715 : Int) * 1099511627776 - (1426053046879 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G003082P08LogUp - q11EdgeS004G003082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1426053046879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1426053046879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1426053046879 : Int) = (1 : Int) * 1099511627776 * (1426053046879 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G003082P08LogUp - q11EdgeS004G003082P08LogDown) / q11EdgeS004G003082P08LogDown) = N3.frac (1) (1426053046879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((533926767205586327725741592366372944392141460398044762644504506315734969305160511415440898451622050135419395582306966039974064800937265608 : Int) * 83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 - (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * 2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875) * (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 : Int) = (1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493 : Int) * 2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 * 83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) = N3.frac (1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493) (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G003082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493 : Int) * 1 + (0 : Int) * 6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000) * (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 : Int) = (1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493 : Int) * 6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogK : Rat) * L2.lo)) = N3.frac (1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493) (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((533926767205586327725741592366372944392141460398044762644504506315734969305160511415440898451622050135419395582306966039974064800937265608 : Int) * 83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 + (479951756492775325396236682467419274464611963690192483335028934583042833182065976024273806595476623829456286578622127722936546885835836685968150054623 : Int) * 2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875) * (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) = (334870732821788734505586671097207987023025399359901974267196400348221231338756724759072302466643366661937023036068744047664280252985805336322921796876187754565687 : Int) * 2053213748181381932862503634036493837687234179706080802048067255525939359312066433897242778947027266833007829537294384631130523549169921875 * 83619764774229248457046244407868896385252869727311006759968162740043358404666192286982213609753351651501010670561446703308915282919443001598245706137600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) = N3.frac (334870732821788734505586671097207987023025399359901974267196400348221231338756724759072302466643366661937023036068744047664280252985805336322921796876187754565687) (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1426053046879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((334870732821788734505586671097207987023025399359901974267196400348221231338756724759072302466643366661937023036068744047664280252985805336322921796876187754565687 : Int) * 1426053046879 + (1 : Int) * 1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000) * (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) = (334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687 : Int) * 1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 * 1426053046879 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogUp - q11EdgeS004G003082P08LogDown) / q11EdgeS004G003082P08LogDown)) = N3.frac (334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687) (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G003082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687 : Int) * 1 + (0 : Int) * 1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000) * (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Int) = (334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687 : Int) * 1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogUp - q11EdgeS004G003082P08LogDown) / q11EdgeS004G003082P08LogDown)) + ((q11EdgeS004G003082P08LogK : Rat) * L2.hi)) = N3.frac (334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687) (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (285921857590 : Int) * 6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 ≤ (1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3408401967824571725331847586815585240962164389741849213828213215853602056673202159742677145790570387365087085473623698336563858671332292475267573884322907651309568 rfl
  have hInt114 : (1674353664035031102028045955375019486015144428531959628927692359307511700767995027485323352025478667093981715110607452105213593595596798461195890134741843664416493 : Int) * 1099511627776 < ((285921857590 : Int)+1) * 6438721887615652131192560819405905021664470969002947520517548530983338597159296806097630447951008077165577821633231396154786476784797111123064919372595200000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3030319919791080405860713232590319780702306579261098306689335315129736540486094646354953302160437689800490736159607697818222618113464818647797345488272292348690431 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogK : Rat) * L2.lo))) = N3.frac (285921857590) 1099511627776 := root129_rdn_cert (285921857590 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((285921857604 : Int)-1) * 1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 < (334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187422871797810262232931716807675241918831623032739238842934056729406142873360168385414686163878806459978619656328011453869600379566819032274845639869529285722111 rfl
  have hInt118 : (334870732822691747461760660460687510430167071654647287862437975151383332963843944965451773149960410226496346113441470741672561565683676760031188565505947754565687 : Int) * 1099511627776 ≤ (285921857604 : Int) * 1287744377523130426238512163881181004332894193800589504103509706196667719431859361219526089590201615433115564326646279230957295356959422224612983874519040000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100321505725320164005580447073505762414062570767850265260575649467261576558499192834111403426322808973136944670318267777087694977392603192338138234649510714277888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogUp - q11EdgeS004G003082P08LogDown) / q11EdgeS004G003082P08LogDown)) + ((q11EdgeS004G003082P08LogK : Rat) * L2.hi))) = N3.frac (285921857604) 1099511627776 := root129_rup_cert (285921857604 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G003082P08LogPositive.lo = N3.frac (142960928795) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G003082P08LogPositive.hi = N3.frac (71480464401) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (285921857590 : Int) * 549755813888 = (142960928795 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogK : Rat) * L2.lo))) = q11EdgeS004G003082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (285921857604 : Int) * 274877906944 = (71480464401 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P08LogY * q11EdgeS004G003082P08LogP6) / ((1 : Rat) - (q11EdgeS004G003082P08LogY ^ 2))))) + ((q11EdgeS004G003082P08LogUp - q11EdgeS004G003082P08LogDown) / q11EdgeS004G003082P08LogDown)) + ((q11EdgeS004G003082P08LogK : Rat) * L2.hi))) = q11EdgeS004G003082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G003082P08LogValue : QI := ⟨((142960928795 : Rat) / 549755813888), ((71480464401 : Rat) / 274877906944)⟩
theorem q11EdgeS004G003082P08LogValue_exact : logI q11EdgeS004G003082P08LogArgument = q11EdgeS004G003082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P08LogArgument q11EdgeS004G003082P08LogK q11EdgeS004G003082P08LogPositive q11EdgeS004G003082P08LogValue q11EdgeS004G003082P08LogK_exact q11EdgeS004G003082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P08LogArgument = N3.frac (59927367046701316533185182602883564195681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (59927367046701316533185182602883564195681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59927367046701316533185182602883564195680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P08LogPositive.lo = N3.frac (142960928795) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G003082P08LogPositive.hi = N3.frac (71480464401) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G003082P08LogValue.lo = N3.frac (142960928795) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G003082P08LogValue.hi = N3.frac (71480464401) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (142960928795 : Int) * 549755813888 = (142960928795 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G003082P08LogPositive.lo = q11EdgeS004G003082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71480464401 : Int) * 274877906944 = (71480464401 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G003082P08LogPositive.hi = q11EdgeS004G003082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P08AtanMagnitude : Rat := ((210342005050699082959 : Rat) / 125234212410000000000)
def q11EdgeS004G003082P08AtanReduced : Rat := ((125234212410000000000 : Rat) / 210342005050699082959)
def q11EdgeS004G003082P08AtanRatio : Rat := ((40126419769300917041 : Rat) / 545918222511398165918)
def q11EdgeS004G003082P08AtanDown : Rat := ((80816985581 : Rat) / 1099511627776)
def q11EdgeS004G003082P08AtanUp : Rat := ((40408492791 : Rat) / 549755813888)
def q11EdgeS004G003082P08AtanIndex : Nat := 2
theorem q11EdgeS004G003082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P08AtanArgument = q11EdgeS004G003082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P08AtanArgument = N3.frac (210342005050699082959) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (210342005050699082959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210342005050699082959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P08AtanMagnitude = N3.frac (210342005050699082959) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (210342005050699082959 : Int) * 125234212410000000000 = (210342005050699082959 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P08AtanArgument = q11EdgeS004G003082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P08AtanMagnitude = q11EdgeS004G003082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P08AtanMagnitude = N3.frac (210342005050699082959) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (210342005050699082959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85107792640699082958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (210342005050699082959 : Int) = (125234212410000000000 : Int) * 1 * (210342005050699082959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P08AtanMagnitude) = N3.frac (125234212410000000000) (210342005050699082959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P08AtanReduced = N3.frac (125234212410000000000) (210342005050699082959) := rfl
  have hInt14 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 210342005050699082959 = (125234212410000000000 : Int) * 210342005050699082959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P08AtanMagnitude) = q11EdgeS004G003082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P08AtanIndex_exact : atIdx q11EdgeS004G003082P08AtanReduced = q11EdgeS004G003082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P08AtanReduced = N3.frac (125234212410000000000) (210342005050699082959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (210342005050699082959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210342005050699082958 rfl
  have hInt12 : (1 : Int) * 210342005050699082959 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 791531694229300917041 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (210342005050699082959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210342005050699082958 rfl
  have hInt24 : (3 : Int) * 210342005050699082959 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370847684127902751123 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (210342005050699082959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210342005050699082958 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (125234212410000000000 : Int) * 8 < (5 : Int) * 210342005050699082959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49836325973495414794 rfl
  have hBridge37 : q11EdgeS004G003082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G003082P08AtanIndex]
theorem q11EdgeS004G003082P08AtanRatio_exact : (q11EdgeS004G003082P08AtanReduced - (q11EdgeS004G003082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P08AtanReduced * ((q11EdgeS004G003082P08AtanIndex : Rat) / 4)) = q11EdgeS004G003082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P08AtanReduced = N3.frac (125234212410000000000) (210342005050699082959) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G003082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G003082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (420684010101398165918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 2 - (1 : Int) * 210342005050699082959) * (420684010101398165918 : Int) = (40126419769300917041 : Int) * 210342005050699082959 * 2 := rfl
  have hBridge16 : (q11EdgeS004G003082P08AtanReduced - ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (40126419769300917041) (420684010101398165918) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (1 : Int) * (210342005050699082959 : Int) = (62617106205000000000 : Int) * 210342005050699082959 * 2 := rfl
  have hBridge22 : (q11EdgeS004G003082P08AtanReduced * ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (62617106205000000000) (210342005050699082959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 210342005050699082959 + (62617106205000000000 : Int) * 1) * (210342005050699082959 : Int) = (272959111255699082959 : Int) * 1 * 210342005050699082959 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P08AtanReduced * ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (272959111255699082959) (210342005050699082959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (420684010101398165918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (210342005050699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545918222511398165918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272959111255699082959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (40126419769300917041 : Int) * 210342005050699082959 * (545918222511398165918 : Int) = (40126419769300917041 : Int) * 420684010101398165918 * (272959111255699082959 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P08AtanReduced - ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P08AtanReduced * ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40126419769300917041) (545918222511398165918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P08AtanRatio = N3.frac (40126419769300917041) (545918222511398165918) := rfl
  have hInt35 : (545918222511398165918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (545918222511398165918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (40126419769300917041 : Int) * 545918222511398165918 = (40126419769300917041 : Int) * 545918222511398165918 := rfl
  have hBridge38 : ((q11EdgeS004G003082P08AtanReduced - ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P08AtanReduced * ((q11EdgeS004G003082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P08AtanDown_exact : rdn q11EdgeS004G003082P08AtanRatio = q11EdgeS004G003082P08AtanDown := by
  have hBridge1 : q11EdgeS004G003082P08AtanRatio = N3.frac (40126419769300917041) (545918222511398165918) := rfl
  have hInt2 : 0 < (545918222511398165918 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80816985581 : Int) * 545918222511398165918 ≤ (40126419769300917041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258302506174595702458 rfl
  have hInt4 : (40126419769300917041 : Int) * 1099511627776 < ((80816985581 : Int)+1) * 545918222511398165918 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287615716336802463459 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P08AtanRatio) = N3.frac (80816985581) 1099511627776 := root129_rdn_cert (80816985581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80816985581 : Int) * 1099511627776 = (80816985581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P08AtanRatio) = q11EdgeS004G003082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P08AtanUp_exact : rup q11EdgeS004G003082P08AtanRatio = q11EdgeS004G003082P08AtanUp := by
  have hBridge1 : q11EdgeS004G003082P08AtanRatio = N3.frac (40126419769300917041) (545918222511398165918) := rfl
  have hInt2 : 0 < (545918222511398165918 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80816985582 : Int)-1) * 545918222511398165918 < (40126419769300917041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258302506174595702457 rfl
  have hInt4 : (40126419769300917041 : Int) * 1099511627776 ≤ (80816985582 : Int) * 545918222511398165918 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287615716336802463460 rfl
  have hBridge5 : (rup q11EdgeS004G003082P08AtanRatio) = N3.frac (80816985582) 1099511627776 := root129_rup_cert (80816985582 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P08AtanUp = N3.frac (40408492791) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80816985582 : Int) * 549755813888 = (40408492791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P08AtanRatio) = q11EdgeS004G003082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P08AtanH0 : Rat := ((8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G003082P08AtanH1 : Rat := ((2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G003082P08AtanH2 : Rat := ((1219719696273823387441561789031522482266288773339913472559496656050933652893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G003082P08AtanH3 : Rat := ((144083360680261442559298376639208290769702106435375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G003082P08AtanH4 : Rat := ((13239401549335324864599887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G003082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P08AtanP1 : Rat := ((6531385158399561907561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082P08AtanP2 : Rat := ((42658992087362070389651816477249785108968721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082P08AtanP3 : Rat := ((278622307791680974168179144932616725465666332322859792412242399481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082P08AtanP4 : Rat := ((1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082P08AtanP5 : Rat := ((11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082P08AtanP6 : Rat := ((77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082P08AtanH6_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 6 0 = q11EdgeS004G003082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P08AtanH5_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 5 1 = q11EdgeS004G003082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6531385158399561907561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH6)) = q11EdgeS004G003082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P08AtanDown ^ 2) 5 0 q11EdgeS004G003082P08AtanH6 q11EdgeS004G003082P08AtanH5 q11EdgeS004G003082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e15e947fca80f06a : q11EdgeS004G003082P08AtanH4 = N3.frac (13239401549335324864599887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanH4_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 4 2 = q11EdgeS004G003082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH4 = N3.frac (13239401549335324864599887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e15e947fca80f06a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6531385158399561907561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6531385158399561907561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH5) = N3.frac (-6531385158399561907561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6531385158399561907561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239401549335324864599887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH5)) = N3.frac (13239401549335324864599887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239401549335324864599887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239401549335324864599887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH5)) = q11EdgeS004G003082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P08AtanDown ^ 2) 4 1 q11EdgeS004G003082P08AtanH5 q11EdgeS004G003082P08AtanH4 q11EdgeS004G003082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20da8583146e4cd7 : q11EdgeS004G003082P08AtanH3 = N3.frac (144083360680261442559298376639208290769702106435375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanH3_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 3 3 = q11EdgeS004G003082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH3 = N3.frac (144083360680261442559298376639208290769702106435375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20da8583146e4cd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P08AtanH4 = N3.frac (13239401549335324864599887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e15e947fca80f06a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6531385158399561907561 : Int) * (13239401549335324864599887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-86471630785420906123774542814818310890745045607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH4) = N3.frac (-86471630785420906123774542814818310890745045607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-86471630785420906123774542814818310890745045607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144083360680261442559298376639208290769702106435375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH4)) = N3.frac (144083360680261442559298376639208290769702106435375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144083360680261442559298376639208290769702106435375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144083360680261442559298376639208290769702106435375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH4)) = q11EdgeS004G003082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P08AtanDown ^ 2) 3 2 q11EdgeS004G003082P08AtanH4 q11EdgeS004G003082P08AtanH3 q11EdgeS004G003082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40e2912728736aa9 : q11EdgeS004G003082P08AtanH2 = N3.frac (1219719696273823387441561789031522482266288773339913472559496656050933652893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanH2_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 2 4 = q11EdgeS004G003082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH2 = N3.frac (1219719696273823387441561789031522482266288773339913472559496656050933652893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40e2912728736aa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P08AtanH3 = N3.frac (144083360680261442559298376639208290769702106435375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20da8583146e4cd7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6531385158399561907561 : Int) * (144083360680261442559298376639208290769702106435375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-941063923519390591932675796664009840431513438978093083755288288970370375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH3) = N3.frac (-941063923519390591932675796664009840431513438978093083755288288970370375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-941063923519390591932675796664009840431513438978093083755288288970370375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219719696273823387441561789031522482266288773339913472559496656050933652893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH3)) = N3.frac (1219719696273823387441561789031522482266288773339913472559496656050933652893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219719696273823387441561789031522482266288773339913472559496656050933652893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219719696273823387441561789031522482266288773339913472559496656050933652893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH3)) = q11EdgeS004G003082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P08AtanDown ^ 2) 2 3 q11EdgeS004G003082P08AtanH3 q11EdgeS004G003082P08AtanH2 q11EdgeS004G003082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03f7b5a3a67402e7 : q11EdgeS004G003082P08AtanH1 = N3.frac (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanH1_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 1 5 = q11EdgeS004G003082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH1 = N3.frac (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03f7b5a3a67402e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P08AtanH2 = N3.frac (1219719696273823387441561789031522482266288773339913472559496656050933652893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40e2912728736aa9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6531385158399561907561 : Int) * (1219719696273823387441561789031522482266288773339913472559496656050933652893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7966459121650471505181992677697378334655839667708713080319111319436255065505775725618976926223973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH2) = N3.frac (-7966459121650471505181992677697378334655839667708713080319111319436255065505775725618976926223973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7966459121650471505181992677697378334655839667708713080319111319436255065505775725618976926223973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH2)) = N3.frac (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH2)) = q11EdgeS004G003082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P08AtanDown ^ 2) 1 4 q11EdgeS004G003082P08AtanH2 q11EdgeS004G003082P08AtanH1 q11EdgeS004G003082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3b85099047be60f : q11EdgeS004G003082P08AtanH0 = N3.frac (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanH0_exact : hsum (-q11EdgeS004G003082P08AtanDown ^ 2) 0 6 = q11EdgeS004G003082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge8 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (-6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P08AtanH0 = N3.frac (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3b85099047be60f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P08AtanH1 = N3.frac (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03f7b5a3a67402e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6531385158399561907561 : Int) * (2459098567367000673661068077948135314031467883654225236208513945715227528211134059550902233485521307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16061319885942453453383582621069226494646439265150238588535122024997474411650274400556230660089640739822651809299429902227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH1) = N3.frac (-16061319885942453453383582621069226494646439265150238588535122024997474411650274400556230660089640739822651809299429902227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16061319885942453453383582621069226494646439265150238588535122024997474411650274400556230660089640739822651809299429902227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH1)) = N3.frac (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P08AtanDown ^ 2)) * q11EdgeS004G003082P08AtanH1)) = q11EdgeS004G003082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P08AtanDown ^ 2) 0 5 q11EdgeS004G003082P08AtanH1 q11EdgeS004G003082P08AtanH0 q11EdgeS004G003082P08AtanH1_exact hBridge33
theorem q11EdgeS004G003082P08AtanP0_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d6090f8bc28840b1 : q11EdgeS004G003082P08AtanP1 = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanP1_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP1 = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6090f8bc28840b1
  have hBridge2 : q11EdgeS004G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge10 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6531385158399561907561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08AtanP0 * (q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6531385158399561907561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6531385158399561907561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P08AtanP0 * (q11EdgeS004G003082P08AtanDown ^ 2)) = q11EdgeS004G003082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08AtanDown ^ 2) 0 q11EdgeS004G003082P08AtanP0 q11EdgeS004G003082P08AtanP1 q11EdgeS004G003082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_294b00d8f58434f5 : q11EdgeS004G003082P08AtanP2 = N3.frac (42658992087362070389651816477249785108968721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanP2_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP2 = N3.frac (42658992087362070389651816477249785108968721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_294b00d8f58434f5
  have hBridge2 : q11EdgeS004G003082P08AtanP1 = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6090f8bc28840b1
  have hBridge3 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge10 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6531385158399561907561 : Int) * (6531385158399561907561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42658992087362070389651816477249785108968721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08AtanP1 * (q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (42658992087362070389651816477249785108968721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42658992087362070389651816477249785108968721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42658992087362070389651816477249785108968721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P08AtanP1 * (q11EdgeS004G003082P08AtanDown ^ 2)) = q11EdgeS004G003082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08AtanDown ^ 2) 1 q11EdgeS004G003082P08AtanP1 q11EdgeS004G003082P08AtanP2 q11EdgeS004G003082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d4de0e981adf46f0 : q11EdgeS004G003082P08AtanP3 = N3.frac (278622307791680974168179144932616725465666332322859792412242399481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanP3_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP3 = N3.frac (278622307791680974168179144932616725465666332322859792412242399481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4de0e981adf46f0
  have hBridge2 : q11EdgeS004G003082P08AtanP2 = N3.frac (42658992087362070389651816477249785108968721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_294b00d8f58434f5
  have hBridge3 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge10 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42658992087362070389651816477249785108968721 : Int) * (6531385158399561907561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (278622307791680974168179144932616725465666332322859792412242399481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08AtanP2 * (q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (278622307791680974168179144932616725465666332322859792412242399481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278622307791680974168179144932616725465666332322859792412242399481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (278622307791680974168179144932616725465666332322859792412242399481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P08AtanP2 * (q11EdgeS004G003082P08AtanDown ^ 2)) = q11EdgeS004G003082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08AtanDown ^ 2) 2 q11EdgeS004G003082P08AtanP2 q11EdgeS004G003082P08AtanP3 q11EdgeS004G003082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8aa80fb6ba471746 : q11EdgeS004G003082P08AtanP4 = N3.frac (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanP4_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP4 = N3.frac (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8aa80fb6ba471746
  have hBridge2 : q11EdgeS004G003082P08AtanP3 = N3.frac (278622307791680974168179144932616725465666332322859792412242399481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4de0e981adf46f0
  have hBridge3 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge10 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278622307791680974168179144932616725465666332322859792412242399481 : Int) * (6531385158399561907561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08AtanP3 * (q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P08AtanP3 * (q11EdgeS004G003082P08AtanDown ^ 2)) = q11EdgeS004G003082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08AtanDown ^ 2) 3 q11EdgeS004G003082P08AtanP3 q11EdgeS004G003082P08AtanP4 q11EdgeS004G003082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_256af298fbf95f64 : q11EdgeS004G003082P08AtanP5 = N3.frac (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanP5_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP5 = N3.frac (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_256af298fbf95f64
  have hBridge2 : q11EdgeS004G003082P08AtanP4 = N3.frac (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8aa80fb6ba471746
  have hBridge3 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge10 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1819789605909619731343318786543412215184267947148177198031137436251494349824152156375841 : Int) * (6531385158399561907561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08AtanP4 * (q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P08AtanP4 * (q11EdgeS004G003082P08AtanDown ^ 2)) = q11EdgeS004G003082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08AtanDown ^ 2) 4 q11EdgeS004G003082P08AtanP4 q11EdgeS004G003082P08AtanP5 q11EdgeS004G003082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3072f5d1a61a65eb : q11EdgeS004G003082P08AtanP6 = N3.frac (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanP6_exact : (q11EdgeS004G003082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P08AtanP6 = N3.frac (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3072f5d1a61a65eb
  have hBridge2 : q11EdgeS004G003082P08AtanP5 = N3.frac (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_256af298fbf95f64
  have hBridge3 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80816985581 : Int) * (80816985581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6531385158399561907561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P08AtanDown ^ 2) = (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanDown) := pow_two q11EdgeS004G003082P08AtanDown
  have hBridge10 : (q11EdgeS004G003082P08AtanDown ^ 2) = N3.frac (6531385158399561907561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11885746823447878009016627823307873460274243467335707688054473084160546679265533419839414657678920598415633801 : Int) * (6531385158399561907561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P08AtanP5 * (q11EdgeS004G003082P08AtanDown ^ 2)) = N3.frac (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P08AtanP5 * (q11EdgeS004G003082P08AtanDown ^ 2)) = q11EdgeS004G003082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P08AtanDown ^ 2) 5 q11EdgeS004G003082P08AtanP5 q11EdgeS004G003082P08AtanP6 q11EdgeS004G003082P08AtanP5_exact hBridge19
def q11EdgeS004G003082P08AtanSeries : QI := ⟨((11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499 : Rat) / (45045 * 2 ^ 520)), ((11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G003082P08AtanShifted : QI := ⟨((7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G003082P08AtanPositive : QI := ⟨((3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151 : Rat) / (859165191650390625 * 2 ^ 520)), ((15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G003082P08AtanValue : QI := ⟨((1136650974901 : Rat) / 1099511627776), ((1136650974903 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5407f78a27818e75 : q11EdgeS004G003082P08AtanSeries.lo = N3.frac (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f781e0c9e9cb903d : q11EdgeS004G003082P08AtanSeries.hi = N3.frac (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanSeries_exact : atser q11EdgeS004G003082P08AtanRatio = q11EdgeS004G003082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P08AtanRatio q11EdgeS004G003082P08AtanDown q11EdgeS004G003082P08AtanUp q11EdgeS004G003082P08AtanH0 q11EdgeS004G003082P08AtanP6 q11EdgeS004G003082P08AtanSeries
    q11EdgeS004G003082P08AtanDown_exact q11EdgeS004G003082P08AtanUp_exact q11EdgeS004G003082P08AtanH0_exact q11EdgeS004G003082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P08AtanDown = N3.frac (80816985581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P08AtanUp = N3.frac (40408492791) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082P08AtanH0 = N3.frac (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3b85099047be60f
  have hBridge7 : q11EdgeS004G003082P08AtanP6 = N3.frac (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3072f5d1a61a65eb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80816985581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80816985581 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (80816985581 : Int) * (8931434507685195809704376348369366918057784132888109233369699548388346535876704464991164918455587945185581839076270634645613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (721811613825240303440040203218764559078774348792428911799591972444403213778378923940989294507218291754940585857722426239408224865906153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanH0) = N3.frac (721811613825240303440040203218764559078774348792428911799591972444403213778378923940989294507218291754940585857722426239408224865906153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80816985581 : Int) * (77630390399162208488249723560703197753825777569012481471190277555605617868507010244836056218242985128868202253976931833852389069361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) = N3.frac (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) / (13 : Rat)) = N3.frac (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((721811613825240303440040203218764559078774348792428911799591972444403213778378923940989294507218291754940585857722426239408224865906153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanH0) - ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) / (13 : Rat))) = N3.frac (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((721811613825240303440040203218764559078774348792428911799591972444403213778378923940989294507218291754940585857722426239408224865906153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6273854141536493037874993716932586311091529453380994947466214328118767145001727000954334835098648718314138928409045399923068415100949945883741 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11344017059063500570592995046221288333627282344441174396340345766736052111948810254284088340567136946445258885105312531842138969272946771349014844168141438674629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanH0) + ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) / (13 : Rat))) = N3.frac (11344017059063500570592995046221288333627282344441174396340345766736052111948810254284088340567136946445258885105312531842138969272946771349014844168141438674629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40408492791 : Int) * 1099511627776 - (80816985581 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G003082P08AtanUp - q11EdgeS004G003082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11344017059063500570592995046221288333627282344441174396340345766736052111948810254284088340567136946445258885105312531842138969272946771349014844168141438674629 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanH0) + ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P08AtanUp - q11EdgeS004G003082P08AtanDown)) = N3.frac (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082P08AtanSeries.lo = N3.frac (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5407f78a27818e75
  have hBridge52 : q11EdgeS004G003082P08AtanSeries.hi = N3.frac (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f781e0c9e9cb903d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanH0) - ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) / (13 : Rat))) = q11EdgeS004G003082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanH0) + ((q11EdgeS004G003082P08AtanDown * q11EdgeS004G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P08AtanUp - q11EdgeS004G003082P08AtanDown)) = q11EdgeS004G003082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_592776a4bd530d1b : q11EdgeS004G003082P08AtanShifted.lo = N3.frac (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ad5da288db63989 : q11EdgeS004G003082P08AtanShifted.hi = N3.frac (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanShifted_exact : atanS q11EdgeS004G003082P08AtanReduced = q11EdgeS004G003082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P08AtanReduced q11EdgeS004G003082P08AtanRatio q11EdgeS004G003082P08AtanIndex q11EdgeS004G003082P08AtanSeries q11EdgeS004G003082P08AtanShifted
    q11EdgeS004G003082P08AtanIndex_exact q11EdgeS004G003082P08AtanRatio_exact q11EdgeS004G003082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P08AtanSeries.lo = N3.frac (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5407f78a27818e75
  have hBridge9 : q11EdgeS004G003082P08AtanSeries.hi = N3.frac (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f781e0c9e9cb903d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11344017059063457092783794198324535859920824001618038532041233836441066171083516391227773478599020332904851651469694614859365094588325304484898194585016464349499 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G003082P08AtanSeries.lo) = N3.frac (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11344017059204119734041978916283872380843315520683619999676689392226502837195135124259224682925456134857753880946206935954502730601272225413488384979763279652549 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G003082P08AtanSeries.hi) = N3.frac (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P08AtanShifted.lo = N3.frac (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592776a4bd530d1b
  have hBridge21 : q11EdgeS004G003082P08AtanShifted.hi = N3.frac (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ad5da288db63989
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G003082P08AtanSeries.lo) = q11EdgeS004G003082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G003082P08AtanSeries.hi) = q11EdgeS004G003082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3179b32208f4d349 : q11EdgeS004G003082P08AtanPositive.lo = N3.frac (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e65e194519c4e70d : q11EdgeS004G003082P08AtanPositive.hi = N3.frac (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P08AtanPositive_exact : atanP q11EdgeS004G003082P08AtanMagnitude = q11EdgeS004G003082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P08AtanMagnitude q11EdgeS004G003082P08AtanReduced q11EdgeS004G003082P08AtanShifted q11EdgeS004G003082P08AtanPositive
    q11EdgeS004G003082P08AtanReduced_exact q11EdgeS004G003082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P08AtanMagnitude = N3.frac (210342005050699082959) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (210342005050699082959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85107792640699082958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P08AtanShifted.lo = N3.frac (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592776a4bd530d1b
  have hBridge24 : q11EdgeS004G003082P08AtanShifted.hi = N3.frac (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ad5da288db63989
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1583665639849622902172480497749533720098141129611879503127550347719227729483525176132327360242276589748986200037598848272298698810290744100549799250507647925687104405375095281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P08AtanShifted.hi) = N3.frac (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7918328199234699876023077811923134358029675510061494440765600705925839664588083192645607672118736396622163305811686760424526236343260747503774074990801328482908760156282725963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P08AtanShifted.lo) = N3.frac (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P08AtanPositive.lo = N3.frac (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3179b32208f4d349
  have hBridge46 : q11EdgeS004G003082P08AtanPositive.hi = N3.frac (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65e194519c4e70d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P08AtanShifted.hi) = q11EdgeS004G003082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P08AtanShifted.lo) = q11EdgeS004G003082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P08AtanValue_exact : atanI q11EdgeS004G003082P08AtanArgument = q11EdgeS004G003082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P08AtanArgument q11EdgeS004G003082P08AtanMagnitude q11EdgeS004G003082P08AtanPositive q11EdgeS004G003082P08AtanValue
    q11EdgeS004G003082P08AtanMagnitude_exact q11EdgeS004G003082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P08AtanArgument = N3.frac (210342005050699082959) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (210342005050699082959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210342005050699082959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P08AtanPositive.lo = N3.frac (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3179b32208f4d349
  have hBridge10 : q11EdgeS004G003082P08AtanPositive.hi = N3.frac (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65e194519c4e70d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1136650974901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 491773557268699625518316346736132449441625126596082340277171100417162466491770510995837393446612339633741219703574388628017215443268683595657509859321393594081172486331826176 rfl
  have hInt13 : (3048608955842476483822113227823545971287745433174505808450006117615295701353415154389393829297700880548349165161971770609747144281655674980870955145215340903009879541054107151 : Int) * 1099511627776 < ((1136650974901 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2457224041384934585176566251135851626790347692684114728568326093100644470689200795498500632729794715543492594026944479344186610978919467006086160645947444805918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P08AtanPositive.lo) = N3.frac (1136650974901) 1099511627776 := root129_rdn_cert (1136650974901 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1136650974903 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2463426862343271456105268831179327973402602197048014056562093969213746796056801259533813720097837338502761947283511746623985387063101258651248407247224967805000089241839992831 rfl
  have hInt17 : (15243044779225797054023615755908604954167129368817231719027980941228782416317755889800943449010675237526871970840576510365133824459734319602634792648368319425619751338495007157 : Int) * 1099511627776 ≤ (1136650974903 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12281561130924899597369144158180592407757261899352971287665391998375287889848055272937876410784197937383407121369082593237033745047839494357469945279119224194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G003082P08AtanPositive.hi) = N3.frac (1136650974903) 1099511627776 := root129_rup_cert (1136650974903 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P08AtanValue.lo = N3.frac (1136650974901) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082P08AtanValue.hi = N3.frac (1136650974903) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136650974901 : Int) * 1099511627776 = (1136650974901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P08AtanPositive.lo) = q11EdgeS004G003082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1136650974903 : Int) * 1099511627776 = (1136650974903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P08AtanPositive.hi) = q11EdgeS004G003082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P08 : EV := ⟨⟨((-136902125213 : Rat) / 549755813888), ((-273804250417 : Rat) / 1099511627776)⟩, ⟨((142960928795 : Rat) / 1099511627776), ((71480464401 : Rat) / 549755813888)⟩, ⟨((1136650974901 : Rat) / 1099511627776), ((1136650974903 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082P08AtU_exact : edge q11EdgeS004G003082P08U q11EdgeS004G003082Y = q11EdgeS004G003082P08 := by
  refine q11Edge082_exact q11EdgeS004G003082P08U q11EdgeS004G003082Y q11EdgeS004G003082P08LogArgument q11EdgeS004G003082P08AtanArgument q11EdgeS004G003082P08LogValue q11EdgeS004G003082P08AtanValue q11EdgeS004G003082P08
    q11EdgeS004G003082P08LogArgument_exact q11EdgeS004G003082P08AtanArgument_exact q11EdgeS004G003082P08LogValue_exact q11EdgeS004G003082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P08U = N3.frac (210342005050699082959) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (210342005050699082959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210342005050699082959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P08LogValue.lo = N3.frac (142960928795) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G003082P08LogValue.hi = N3.frac (71480464401) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (142960928795 : Int) * (1099511627776 : Int) = (142960928795 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) = N3.frac (142960928795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (71480464401 : Int) * (549755813888 : Int) = (71480464401 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) = N3.frac (71480464401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P08AtanValue.lo = N3.frac (1136650974901) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082P08AtanValue.hi = N3.frac (1136650974903) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((142960928795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-956550698981 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) - (1 : Rat)) = N3.frac (-956550698981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210342005050699082959 : Int) * (-956550698981 : Int) * (236343954543252790950578094080000 : Int) = (-201202791956311240147127155764779 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) - (1 : Rat))) = N3.frac (-201202791956311240147127155764779) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1136650974901 : Int) * (369287428973832485860278272 : Int) = (222418108791852207377203125 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.lo) = N3.frac (222418108791852207377203125) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3874491058086111327058657280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-201202791956311240147127155764779 : Int) * 369287428973832485860278272 + (222418108791852207377203125 : Int) * 236343954543252790950578094080000) * (3874491058086111327058657280000 : Int) = (-964839382451243072552740258439 : Int) * 236343954543252790950578094080000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.lo)) = N3.frac (-964839382451243072552740258439) (3874491058086111327058657280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((71480464401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-478275349487 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) - (1 : Rat)) = N3.frac (-478275349487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (210342005050699082959 : Int) * (-478275349487 : Int) * (118171977271626395475289047040000 : Int) = (-100601395977419423055886131092033 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) - (1 : Rat))) = N3.frac (-100601395977419423055886131092033) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1136650974903 : Int) * (369287428973832485860278272 : Int) = (222418108792243564290984375 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.hi) = N3.frac (222418108792243564290984375) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-100601395977419423055886131092033 : Int) * 369287428973832485860278272 + (222418108792243564290984375 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (-29427601163901482482771131092033 : Int) * 118171977271626395475289047040000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.hi)) = N3.frac (-29427601163901482482771131092033) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3874491058086111327058657280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-273804250426 : Int) * 3874491058086111327058657280000 ≤ (-964839382451243072552740258439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150458409376678718836190478336 rfl
  have hInt80 : (-964839382451243072552740258439 : Int) * 1099511627776 < ((-273804250426 : Int)+1) * 3874491058086111327058657280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3724032648709432608222466801663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.lo))) = N3.frac (-273804250426) 1099511627776 := root129_rdn_cert (-273804250426 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-273804250417 : Int)-1) * 118171977271626395475289047040000 < (-29427601163901482482771131092033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6366817323508144410853367611391 rfl
  have hInt84 : (-29427601163901482482771131092033 : Int) * 1099511627776 ≤ (-273804250417 : Int) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111805159948118251064435679428608 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.hi))) = N3.frac (-273804250417) 1099511627776 := root129_rup_cert (-273804250417 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P08.g.lo = N3.frac (-136902125213) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-273804250426 : Int) * 549755813888 = (-136902125213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.lo))) = q11EdgeS004G003082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P08.g.hi = N3.frac (-273804250417) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-273804250417 : Int) * 1099511627776 = (-273804250417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P08AtanValue.hi))) = q11EdgeS004G003082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P08.l.lo = N3.frac (142960928795) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (142960928795 : Int) * 1099511627776 = (142960928795 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.lo) = q11EdgeS004G003082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P08.l.hi = N3.frac (71480464401) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (71480464401 : Int) * 549755813888 = (71480464401 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P08LogValue.hi) = q11EdgeS004G003082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P08.a.lo = N3.frac (1136650974901) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1136650974901 : Int) * 1099511627776 = (1136650974901 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082P08AtanValue.lo = q11EdgeS004G003082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P08.a.hi = N3.frac (1136650974903) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1136650974903 : Int) * 1099511627776 = (1136650974903 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082P08AtanValue.hi = q11EdgeS004G003082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P08_exact : edge (q11EdgeS004G003082X - pinnedEdge 8) q11EdgeS004G003082Y = q11EdgeS004G003082P08 := by
  rw [q11EdgeS004G003082P08U_exact]
  exact q11EdgeS004G003082P08AtU_exact

end Li2Lean.P0.Q11Data
end
