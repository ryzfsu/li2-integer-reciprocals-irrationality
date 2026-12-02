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
def q11EdgeS004G003082P00U : Rat := ((425295579503849287959 : Rat) / 214953574453150205000)
def q11EdgeS004G003082P00LogArgument : Rat := ((196559937903467988564485371498791302385681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082P00AtanArgument : Rat := ((47255064389316587551 : Rat) / 13914912490000000000)
theorem q11EdgeS004G003082P00U_exact : q11EdgeS004G003082X - pinnedEdge 0 = q11EdgeS004G003082P00U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (8 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (425295579503849287959 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 0) = N3.frac (425295579503849287959) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P00U = N3.frac (425295579503849287959) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (425295579503849287959 : Int) * 214953574453150205000 = (425295579503849287959 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 0) = q11EdgeS004G003082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P00LogArgument_exact : q11EdgeS004G003082P00U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P00LogArgument := by
  have hBridge1 : q11EdgeS004G003082P00U = N3.frac (425295579503849287959) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (425295579503849287959 : Int) * (425295579503849287959 : Int) * (46205039170185988452510448291542025000000 : Int) = (180876329945514990556385371498791302385681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082P00U * q11EdgeS004G003082P00U) = N3.frac (180876329945514990556385371498791302385681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00U ^ 2) = (q11EdgeS004G003082P00U * q11EdgeS004G003082P00U) := pow_two q11EdgeS004G003082P00U
  have hBridge8 : (q11EdgeS004G003082P00U ^ 2) = N3.frac (180876329945514990556385371498791302385681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((180876329945514990556385371498791302385681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (196559937903467988564485371498791302385681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P00U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (196559937903467988564485371498791302385681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P00LogArgument = N3.frac (196559937903467988564485371498791302385681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196559937903467988564485371498791302385681 : Int) * 46205039170185988452510448291542025000000 = (196559937903467988564485371498791302385681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082P00U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P00AtanArgument_exact : q11EdgeS004G003082P00U / q11EdgeS004G003082Y = q11EdgeS004G003082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P00U = N3.frac (425295579503849287959) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13914912490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (425295579503849287959 : Int) * 42990714890630041 * (13914912490000000000 : Int) = (47255064389316587551 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P00U / q11EdgeS004G003082Y) = N3.frac (47255064389316587551) (13914912490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P00AtanArgument = N3.frac (47255064389316587551) (13914912490000000000) := rfl
  have hInt10 : (13914912490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13914912490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47255064389316587551 : Int) * 13914912490000000000 = (47255064389316587551 : Int) * 13914912490000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P00U / q11EdgeS004G003082Y) = q11EdgeS004G003082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P00LogK : Int := 2
def q11EdgeS004G003082P00LogDown : Rat := ((584676317673 : Rat) / 549755813888)
def q11EdgeS004G003082P00LogUp : Rat := ((1169352635347 : Rat) / 1099511627776)
def q11EdgeS004G003082P00LogY : Rat := ((34920503785 : Rat) / 1134432131561)
theorem q11EdgeS004G003082P00LogK_exact : logRed q11EdgeS004G003082P00LogArgument = q11EdgeS004G003082P00LogK := by
  have hBridge1 : q11EdgeS004G003082P00LogArgument = N3.frac (196559937903467988564485371498791302385681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15646360210854899173023641115724553795279 : Int) * 196559937903467988564485371498791302385681 + (66560869695039190083539583675629203316383 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P00LogArgument.num = (196559937903467988564485371498791302385681 : Int) ∧ q11EdgeS004G003082P00LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (-15646360210854899173023641115724553795279) (66560869695039190083539583675629203316383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 196559937903467988564485371498791302385681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (196559937903467988564485371498791302385681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 196559937903467988564485371498791302385681 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (196559937903467988564485371498791302385681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (196559937903467988564485371498791302385681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P00LogArgument / pow2z (2 : Int)) = N3.frac (196559937903467988564485371498791302385681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (196559937903467988564485371498791302385681 : Int) * 3 ≤ (4 : Int) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149600813012571849546711058168298492842957 rfl
  have hBridge42 : (q11EdgeS004G003082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (184820156680743953810041793166168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184820156680743953810041793166168099999999 rfl
  have hInt45 : (2 : Int) * 184820156680743953810041793166168100000000 ≤ (196559937903467988564485371498791302385681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220039500348916058073372528164037707157043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G003082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 196559937903467988564485371498791302385681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G003082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G003082P00LogDown_exact : rdn (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK) = q11EdgeS004G003082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogArgument = N3.frac (196559937903467988564485371498791302385681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196559937903467988564485371498791302385681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (196559937903467988564485371498791302385681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK) = N3.frac (196559937903467988564485371498791302385681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (184820156680743953810041793166168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1169352635346 : Int) * 184820156680743953810041793166168100000000 ≤ (196559937903467988564485371498791302385681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102998502417796043117980679153485864275456 rfl
  have hInt18 : (196559937903467988564485371498791302385681 : Int) * 1099511627776 < ((1169352635346 : Int)+1) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81821654262947910692061114012682235724543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK)) = N3.frac (1169352635346) 1099511627776 := root129_rdn_cert (1169352635346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P00LogDown = N3.frac (584676317673) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1169352635346 : Int) * 549755813888 = (584676317673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK)) = q11EdgeS004G003082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P00LogUp_exact : rup (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK) = q11EdgeS004G003082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogArgument = N3.frac (196559937903467988564485371498791302385681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (184820156680743953810041793166168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196559937903467988564485371498791302385681 : Int) * 1 * (184820156680743953810041793166168100000000 : Int) = (196559937903467988564485371498791302385681 : Int) * 46205039170185988452510448291542025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK) = N3.frac (196559937903467988564485371498791302385681) (184820156680743953810041793166168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (184820156680743953810041793166168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1169352635347 : Int)-1) * 184820156680743953810041793166168100000000 < (196559937903467988564485371498791302385681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102998502417796043117980679153485864275455 rfl
  have hInt18 : (196559937903467988564485371498791302385681 : Int) * 1099511627776 ≤ (1169352635347 : Int) * 184820156680743953810041793166168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81821654262947910692061114012682235724544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK)) = N3.frac (1169352635347) 1099511627776 := root129_rup_cert (1169352635347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P00LogUp = N3.frac (1169352635347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1169352635347 : Int) * 1099511627776 = (1169352635347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P00LogArgument / pow2z q11EdgeS004G003082P00LogK)) = q11EdgeS004G003082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P00LogY_exact : logCoordinate q11EdgeS004G003082P00LogDown = q11EdgeS004G003082P00LogY := by
  have hBridge1 : q11EdgeS004G003082P00LogDown = N3.frac (584676317673) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((584676317673 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34920503785 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P00LogDown - (1 : Rat)) = N3.frac (34920503785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((584676317673 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1134432131561 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P00LogDown + (1 : Rat)) = N3.frac (1134432131561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34920503785 : Int) * 549755813888 * (1134432131561 : Int) = (34920503785 : Int) * 549755813888 * (1134432131561 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P00LogDown - (1 : Rat)) / (q11EdgeS004G003082P00LogDown + (1 : Rat))) = N3.frac (34920503785) (1134432131561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P00LogDown = ((q11EdgeS004G003082P00LogDown - (1 : Rat)) / (q11EdgeS004G003082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P00LogDown = N3.frac (34920503785) (1134432131561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt23 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34920503785 : Int) * 1134432131561 = (34920503785 : Int) * 1134432131561 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P00LogDown = q11EdgeS004G003082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P00LogH0 : Rat := ((2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468 : Rat) / 2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493)
def q11EdgeS004G003082P00LogH1 : Rat := ((633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671 : Rat) / 1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733)
def q11EdgeS004G003082P00LogH2 : Rat := ((1478081585716170585853336923209475452226596713889787568227413947175398558048 : Rat) / 7385405619996087869005168793160304971437138445555265228222924102282930295865)
def q11EdgeS004G003082P00LogH3 : Rat := ((164085222217948195775466440603236941672024885354959 : Rat) / 1147750023545061982994629518216842567576481714825813)
def q11EdgeS004G003082P00LogH4 : Rat := ((14167273846559757929199956 : Rat) / 127406689850685367217375379)
def q11EdgeS004G003082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P00LogP1 : Rat := ((1219441584598199326225 : Rat) / 1286936261118034012296721)
def q11EdgeS004G003082P00LogP2 : Rat := ((1487037778247367324196935914696043972750625 : Rat) / 1656204940180464621925872320659224484237347351841)
def q11EdgeS004G003082P00LogP3 : Rat := ((1813355704663355350667249154478120944045352567162396134947640625 : Rat) / 2131430193361064320059211772917836932593690749077998622863758759677613361)
def q11EdgeS004G003082P00LogP4 : Rat := ((2211281353934866396308425027076357545733252992570969559555148068894972797528437890625 : Rat) / 2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281)
def q11EdgeS004G003082P00LogP5 : Rat := ((2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625 : Rat) / 3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601)
def q11EdgeS004G003082P00LogP6 : Rat := ((3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625 : Rat) / 4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321)
theorem q11EdgeS004G003082P00LogH6_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 6 0 = q11EdgeS004G003082P00LogH6 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P00LogH5_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 5 1 = q11EdgeS004G003082P00LogH5 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1219441584598199326225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1286936261118034012296721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH6)) = q11EdgeS004G003082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 5 0 q11EdgeS004G003082P00LogH6 q11EdgeS004G003082P00LogH5 q11EdgeS004G003082P00LogH6_exact hBridge32
theorem q11EdgeS004G003082P00LogH4_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 4 2 = q11EdgeS004G003082P00LogH4 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH4 = N3.frac (14167273846559757929199956) (127406689850685367217375379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14156298872298374135263931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1219441584598199326225 : Int) * (1 : Int) * (14156298872298374135263931 : Int) = (1219441584598199326225 : Int) * 1286936261118034012296721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH5) = N3.frac (1219441584598199326225) (14156298872298374135263931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14156298872298374135263931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127406689850685367217375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14156298872298374135263931 + (1219441584598199326225 : Int) * 9) * (127406689850685367217375379 : Int) = (14167273846559757929199956 : Int) * 9 * 14156298872298374135263931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH5)) = N3.frac (14167273846559757929199956) (127406689850685367217375379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127406689850685367217375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127406689850685367217375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14167273846559757929199956 : Int) * 127406689850685367217375379 = (14167273846559757929199956 : Int) * 127406689850685367217375379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH5)) = q11EdgeS004G003082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 4 1 q11EdgeS004G003082P00LogH5 q11EdgeS004G003082P00LogH4 q11EdgeS004G003082P00LogH5_exact hBridge32
theorem q11EdgeS004G003082P00LogH3_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 3 3 = q11EdgeS004G003082P00LogH3 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH3 = N3.frac (164085222217948195775466440603236941672024885354959) (1147750023545061982994629518216842567576481714825813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P00LogH4 = N3.frac (14167273846559757929199956) (127406689850685367217375379) := rfl
  have hInt19 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127406689850685367217375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163964289077865997570661359745263223939497387832259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1219441584598199326225 : Int) * (14167273846559757929199956 : Int) * (163964289077865997570661359745263223939497387832259 : Int) = (17276162868885457829297265424816818932499646100 : Int) * 1286936261118034012296721 * 127406689850685367217375379 := rfl
  have hBridge23 : ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH4) = N3.frac (17276162868885457829297265424816818932499646100) (163964289077865997570661359745263223939497387832259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163964289077865997570661359745263223939497387832259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1147750023545061982994629518216842567576481714825813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163964289077865997570661359745263223939497387832259 + (17276162868885457829297265424816818932499646100 : Int) * 7) * (1147750023545061982994629518216842567576481714825813 : Int) = (164085222217948195775466440603236941672024885354959 : Int) * 7 * 163964289077865997570661359745263223939497387832259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH4)) = N3.frac (164085222217948195775466440603236941672024885354959) (1147750023545061982994629518216842567576481714825813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1147750023545061982994629518216842567576481714825813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1147750023545061982994629518216842567576481714825813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164085222217948195775466440603236941672024885354959 : Int) * 1147750023545061982994629518216842567576481714825813 = (164085222217948195775466440603236941672024885354959 : Int) * 1147750023545061982994629518216842567576481714825813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH4)) = q11EdgeS004G003082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 3 2 q11EdgeS004G003082P00LogH4 q11EdgeS004G003082P00LogH3 q11EdgeS004G003082P00LogH4_exact hBridge32
theorem q11EdgeS004G003082P00LogH2_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 2 4 = q11EdgeS004G003082P00LogH2 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH2 = N3.frac (1478081585716170585853336923209475452226596713889787568227413947175398558048) (7385405619996087869005168793160304971437138445555265228222924102282930295865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P00LogH3 = N3.frac (164085222217948195775466440603236941672024885354959) (1147750023545061982994629518216842567576481714825813) := rfl
  have hInt19 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1147750023545061982994629518216842567576481714825813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1477081123999217573801033758632060994287427689111053045644584820456586059173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1219441584598199326225 : Int) * (164085222217948195775466440603236941672024885354959 : Int) * (1477081123999217573801033758632060994287427689111053045644584820456586059173 : Int) = (200092343390602410460632915482891587833804955746904516565825343762499775 : Int) * 1286936261118034012296721 * 1147750023545061982994629518216842567576481714825813 := rfl
  have hBridge23 : ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH3) = N3.frac (200092343390602410460632915482891587833804955746904516565825343762499775) (1477081123999217573801033758632060994287427689111053045644584820456586059173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1477081123999217573801033758632060994287427689111053045644584820456586059173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7385405619996087869005168793160304971437138445555265228222924102282930295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1477081123999217573801033758632060994287427689111053045644584820456586059173 + (200092343390602410460632915482891587833804955746904516565825343762499775 : Int) * 5) * (7385405619996087869005168793160304971437138445555265228222924102282930295865 : Int) = (1478081585716170585853336923209475452226596713889787568227413947175398558048 : Int) * 5 * 1477081123999217573801033758632060994287427689111053045644584820456586059173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH3)) = N3.frac (1478081585716170585853336923209475452226596713889787568227413947175398558048) (7385405619996087869005168793160304971437138445555265228222924102282930295865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7385405619996087869005168793160304971437138445555265228222924102282930295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7385405619996087869005168793160304971437138445555265228222924102282930295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1478081585716170585853336923209475452226596713889787568227413947175398558048 : Int) * 7385405619996087869005168793160304971437138445555265228222924102282930295865 = (1478081585716170585853336923209475452226596713889787568227413947175398558048 : Int) * 7385405619996087869005168793160304971437138445555265228222924102282930295865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH3)) = q11EdgeS004G003082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 2 3 q11EdgeS004G003082P00LogH3 q11EdgeS004G003082P00LogH2 q11EdgeS004G003082P00LogH3_exact hBridge32
theorem q11EdgeS004G003082P00LogH1_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 1 5 = q11EdgeS004G003082P00LogH1 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH1 = N3.frac (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671) (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P00LogH2 = N3.frac (1478081585716170585853336923209475452226596713889787568227413947175398558048) (7385405619996087869005168793160304971437138445555265228222924102282930295865) := rfl
  have hInt19 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7385405619996087869005168793160304971437138445555265228222924102282930295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1219441584598199326225 : Int) * (1478081585716170585853336923209475452226596713889787568227413947175398558048 : Int) * (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) = (360486830210229248461638799573775754680828040754516936779283151637856116846372045470430030241760 : Int) * 1286936261118034012296721 * 7385405619996087869005168793160304971437138445555265228222924102282930295865 := rfl
  have hBridge23 : ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH2) = N3.frac (360486830210229248461638799573775754680828040754516936779283151637856116846372045470430030241760) (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 + (360486830210229248461638799573775754680828040754516936779283151637856116846372045470430030241760 : Int) * 3) * (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) = (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671 : Int) * 3 * 1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH2)) = N3.frac (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671) (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671 : Int) * 1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 = (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671 : Int) * 1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH2)) = q11EdgeS004G003082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 1 4 q11EdgeS004G003082P00LogH2 q11EdgeS004G003082P00LogH1 q11EdgeS004G003082P00LogH2_exact hBridge32
theorem q11EdgeS004G003082P00LogH0_exact : hsum (q11EdgeS004G003082P00LogY ^ 2) 0 6 = q11EdgeS004G003082P00LogH0 := by
  have hBridge1 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt2 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge6 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge8 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P00LogH0 = N3.frac (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468) (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P00LogH1 = N3.frac (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671) (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733) := rfl
  have hInt19 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1219441584598199326225 : Int) * (633996906526068976883918994319418773323615120844743504245489436351212995785620621729189518076865671 : Int) * (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) = (773122192324506012777214329930394473340442080205068006061377880191987563722853171924929705421716471728376366152032521975 : Int) * 1286936261118034012296721 * 1900909259087576242906372066559534992706802878411966961926130459598725419006322749051157264139871733 := rfl
  have hBridge23 : ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH1) = N3.frac (773122192324506012777214329930394473340442080205068006061377880191987563722853171924929705421716471728376366152032521975) (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 + (773122192324506012777214329930394473340442080205068006061377880191987563722853171924929705421716471728376366152032521975 : Int) * 1) * (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) = (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468 : Int) * 1 * 2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH1)) = N3.frac (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468) (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468 : Int) * 2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 = (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468 : Int) * 2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P00LogY ^ 2) * q11EdgeS004G003082P00LogH1)) = q11EdgeS004G003082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 0 5 q11EdgeS004G003082P00LogH1 q11EdgeS004G003082P00LogH0 q11EdgeS004G003082P00LogH1_exact hBridge32
theorem q11EdgeS004G003082P00LogP0_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P00LogP0 := by
  have hBridge1 : q11EdgeS004G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P00LogP1_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P00LogP1 := by
  have hBridge1 : q11EdgeS004G003082P00LogP1 = N3.frac (1219441584598199326225) (1286936261118034012296721) := rfl
  have hBridge2 : q11EdgeS004G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt4 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge8 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge10 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1219441584598199326225 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1 * 1286936261118034012296721 := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogP0 * (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1219441584598199326225 : Int) * 1286936261118034012296721 = (1219441584598199326225 : Int) * 1286936261118034012296721 := rfl
  have hBridge19 : (q11EdgeS004G003082P00LogP0 * (q11EdgeS004G003082P00LogY ^ 2)) = q11EdgeS004G003082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 0 q11EdgeS004G003082P00LogP0 q11EdgeS004G003082P00LogP1 q11EdgeS004G003082P00LogP0_exact hBridge19
theorem q11EdgeS004G003082P00LogP2_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P00LogP2 := by
  have hBridge1 : q11EdgeS004G003082P00LogP2 = N3.frac (1487037778247367324196935914696043972750625) (1656204940180464621925872320659224484237347351841) := rfl
  have hBridge2 : q11EdgeS004G003082P00LogP1 = N3.frac (1219441584598199326225) (1286936261118034012296721) := rfl
  have hBridge3 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt4 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge8 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge10 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge9.trans hBridge8
  have hInt11 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1656204940180464621925872320659224484237347351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1219441584598199326225 : Int) * (1219441584598199326225 : Int) * (1656204940180464621925872320659224484237347351841 : Int) = (1487037778247367324196935914696043972750625 : Int) * 1286936261118034012296721 * 1286936261118034012296721 := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogP1 * (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (1487037778247367324196935914696043972750625) (1656204940180464621925872320659224484237347351841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1656204940180464621925872320659224484237347351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1656204940180464621925872320659224484237347351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1487037778247367324196935914696043972750625 : Int) * 1656204940180464621925872320659224484237347351841 = (1487037778247367324196935914696043972750625 : Int) * 1656204940180464621925872320659224484237347351841 := rfl
  have hBridge19 : (q11EdgeS004G003082P00LogP1 * (q11EdgeS004G003082P00LogY ^ 2)) = q11EdgeS004G003082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 1 q11EdgeS004G003082P00LogP1 q11EdgeS004G003082P00LogP2 q11EdgeS004G003082P00LogP1_exact hBridge19
theorem q11EdgeS004G003082P00LogP3_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P00LogP3 := by
  have hBridge1 : q11EdgeS004G003082P00LogP3 = N3.frac (1813355704663355350667249154478120944045352567162396134947640625) (2131430193361064320059211772917836932593690749077998622863758759677613361) := rfl
  have hBridge2 : q11EdgeS004G003082P00LogP2 = N3.frac (1487037778247367324196935914696043972750625) (1656204940180464621925872320659224484237347351841) := rfl
  have hBridge3 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt4 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge8 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge10 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge9.trans hBridge8
  have hInt11 : (1656204940180464621925872320659224484237347351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2131430193361064320059211772917836932593690749077998622863758759677613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1487037778247367324196935914696043972750625 : Int) * (1219441584598199326225 : Int) * (2131430193361064320059211772917836932593690749077998622863758759677613361 : Int) = (1813355704663355350667249154478120944045352567162396134947640625 : Int) * 1656204940180464621925872320659224484237347351841 * 1286936261118034012296721 := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogP2 * (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (1813355704663355350667249154478120944045352567162396134947640625) (2131430193361064320059211772917836932593690749077998622863758759677613361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2131430193361064320059211772917836932593690749077998622863758759677613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2131430193361064320059211772917836932593690749077998622863758759677613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1813355704663355350667249154478120944045352567162396134947640625 : Int) * 2131430193361064320059211772917836932593690749077998622863758759677613361 = (1813355704663355350667249154478120944045352567162396134947640625 : Int) * 2131430193361064320059211772917836932593690749077998622863758759677613361 := rfl
  have hBridge19 : (q11EdgeS004G003082P00LogP2 * (q11EdgeS004G003082P00LogY ^ 2)) = q11EdgeS004G003082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 2 q11EdgeS004G003082P00LogP2 q11EdgeS004G003082P00LogP3 q11EdgeS004G003082P00LogP2_exact hBridge19
theorem q11EdgeS004G003082P00LogP4_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P00LogP4 := by
  have hBridge1 : q11EdgeS004G003082P00LogP4 = N3.frac (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625) (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281) := rfl
  have hBridge2 : q11EdgeS004G003082P00LogP3 = N3.frac (1813355704663355350667249154478120944045352567162396134947640625) (2131430193361064320059211772917836932593690749077998622863758759677613361) := rfl
  have hBridge3 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt4 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge8 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge10 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge9.trans hBridge8
  have hInt11 : (2131430193361064320059211772917836932593690749077998622863758759677613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1813355704663355350667249154478120944045352567162396134947640625 : Int) * (1219441584598199326225 : Int) * (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 : Int) = (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625 : Int) * 2131430193361064320059211772917836932593690749077998622863758759677613361 * 1286936261118034012296721 := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogP3 * (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625) (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625 : Int) * 2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 = (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625 : Int) * 2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 := rfl
  have hBridge19 : (q11EdgeS004G003082P00LogP3 * (q11EdgeS004G003082P00LogY ^ 2)) = q11EdgeS004G003082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 3 q11EdgeS004G003082P00LogP3 q11EdgeS004G003082P00LogP4 q11EdgeS004G003082P00LogP3_exact hBridge19
theorem q11EdgeS004G003082P00LogP5_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P00LogP5 := by
  have hBridge1 : q11EdgeS004G003082P00LogP5 = N3.frac (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625) (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601) := rfl
  have hBridge2 : q11EdgeS004G003082P00LogP4 = N3.frac (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625) (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281) := rfl
  have hBridge3 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt4 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge8 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge10 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge9.trans hBridge8
  have hInt11 : (2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2211281353934866396308425027076357545733252992570969559555148068894972797528437890625 : Int) * (1219441584598199326225 : Int) * (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 : Int) = (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625 : Int) * 2743014803878176396690291582336991331467248020796489122548528801729762509388633115513935446089281 * 1286936261118034012296721 := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogP4 * (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625) (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625 : Int) * 3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 = (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625 : Int) * 3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 := rfl
  have hBridge19 : (q11EdgeS004G003082P00LogP4 * (q11EdgeS004G003082P00LogY ^ 2)) = q11EdgeS004G003082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 4 q11EdgeS004G003082P00LogP4 q11EdgeS004G003082P00LogP5 q11EdgeS004G003082P00LogP4_exact hBridge19
theorem q11EdgeS004G003082P00LogP6_exact : (q11EdgeS004G003082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P00LogP6 := by
  have hBridge1 : q11EdgeS004G003082P00LogP6 = N3.frac (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625) (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321) := rfl
  have hBridge2 : q11EdgeS004G003082P00LogP5 = N3.frac (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625) (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601) := rfl
  have hBridge3 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hInt4 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge8 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge10 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge9.trans hBridge8
  have hInt11 : (3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2696528438234785127160460398370330013007314936218309915853131017508701343398072194160583641448635244140625 : Int) * (1219441584598199326225 : Int) * (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 : Int) = (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625 : Int) * 3530085215894397674546101038939136281623275243308399488657736793776428464348023320948670071753980211597678986124429547601 * 1286936261118034012296721 := rfl
  have hBridge15 : (q11EdgeS004G003082P00LogP5 * (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625) (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625 : Int) * 4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 = (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625 : Int) * 4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 := rfl
  have hBridge19 : (q11EdgeS004G003082P00LogP5 * (q11EdgeS004G003082P00LogY ^ 2)) = q11EdgeS004G003082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00LogY ^ 2) 5 q11EdgeS004G003082P00LogP5 q11EdgeS004G003082P00LogP6 q11EdgeS004G003082P00LogP5_exact hBridge19
def q11EdgeS004G003082P00LogPositive : QI := ⟨((1591959298263 : Rat) / 1099511627776), ((1591959298265 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P00LogPositive_exact : logPos q11EdgeS004G003082P00LogArgument q11EdgeS004G003082P00LogK = q11EdgeS004G003082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P00LogArgument q11EdgeS004G003082P00LogK q11EdgeS004G003082P00LogDown q11EdgeS004G003082P00LogUp q11EdgeS004G003082P00LogY q11EdgeS004G003082P00LogH0 q11EdgeS004G003082P00LogP6 q11EdgeS004G003082P00LogPositive
    q11EdgeS004G003082P00LogDown_exact q11EdgeS004G003082P00LogUp_exact q11EdgeS004G003082P00LogY_exact q11EdgeS004G003082P00LogH0_exact q11EdgeS004G003082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P00LogDown = N3.frac (584676317673) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082P00LogUp = N3.frac (1169352635347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P00LogY = N3.frac (34920503785) (1134432131561) := rfl
  have hBridge7 : q11EdgeS004G003082P00LogH0 = N3.frac (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468) (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493) := rfl
  have hBridge8 : q11EdgeS004G003082P00LogP6 = N3.frac (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625) (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (584676317673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584676317672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1134432131561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134432131560 rfl
  have hInt15 : (0 : Int) * 1134432131561 ≤ (34920503785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34920503785 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G003082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34920503785 : Int) * (2447122176807142094473225234314751837638270185692925913645872975967256913356903014589353289430930003108919913750381709009468 : Int) * (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) = (85454739237551244725085089376045803427582919480342472215195290406893809078947148776845421764274991669635099615382078014659895894836380 : Int) * 1134432131561 * 2446349054614817588460448019984821443164929743612720845639811598087064925793180161417428359725508286637191537384229676487493 := rfl
  have hBridge21 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0) = N3.frac (85454739237551244725085089376045803427582919480342472215195290406893809078947148776845421764274991669635099615382078014659895894836380) (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (85454739237551244725085089376045803427582919480342472215195290406893809078947148776845421764274991669635099615382078014659895894836380 : Int) * (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) = (170909478475102489450170178752091606855165838960684944430390580813787618157894297553690843528549983339270199230764156029319791789672760 : Int) * 1 * 2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) = N3.frac (170909478475102489450170178752091606855165838960684944430390580813787618157894297553690843528549983339270199230764156029319791789672760) (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5153719126218126319054242105882232785836085732624197508734943294683803868940493702601818566803000601064406727849962142794678842570427767575832615481716907081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34920503785 : Int) * (3288258911635134034262793241783024607430307231220786094433020640521921920706626920689016804603380330520401054740710254150390625 : Int) * (5153719126218126319054242105882232785836085732624197508734943294683803868940493702601818566803000601064406727849962142794678842570427767575832615481716907081 : Int) = (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * 1134432131561 * 4542994669171184035908806484376095609814048977706993413995006096519497691125477737266616222276614007830166324385639985733386117017517865005716321 := rfl
  have hBridge31 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) = N3.frac (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625) (5153719126218126319054242105882232785836085732624197508734943294683803868940493702601818566803000601064406727849962142794678842570427767575832615481716907081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1134432131561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34920503785 : Int) * (34920503785 : Int) * (1286936261118034012296721 : Int) = (1219441584598199326225 : Int) * 1134432131561 * 1134432131561 := rfl
  have hBridge36 : (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) = N3.frac (1219441584598199326225) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G003082P00LogY ^ 2) = (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogY) := pow_two q11EdgeS004G003082P00LogY
  have hBridge38 : (q11EdgeS004G003082P00LogY ^ 2) = N3.frac (1219441584598199326225) (1286936261118034012296721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1286936261118034012296721 - (1219441584598199326225 : Int) * 1) * (1286936261118034012296721 : Int) = (1285716819533435812970496 : Int) * 1 * 1286936261118034012296721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2)) = N3.frac (1285716819533435812970496) (1286936261118034012296721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5153719126218126319054242105882232785836085732624197508734943294683803868940493702601818566803000601064406727849962142794678842570427767575832615481716907081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1286936261118034012296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5148835699114759411357709944003111399496863925552680325513056950104699666033422068961508130471959248633335350652854489280097423531733062755248872981430009856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1285716819533435812970496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * 1286936261118034012296721 * (5148835699114759411357709944003111399496863925552680325513056950104699666033422068961508130471959248633335350652854489280097423531733062755248872981430009856 : Int) = (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * 5153719126218126319054242105882232785836085732624197508734943294683803868940493702601818566803000601064406727849962142794678842570427767575832615481716907081 * (1285716819533435812970496 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))) = N3.frac (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625) (5148835699114759411357709944003111399496863925552680325513056950104699666033422068961508130471959248633335350652854489280097423531733062755248872981430009856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5148835699114759411357709944003111399496863925552680325513056950104699666033422068961508130471959248633335350652854489280097423531733062755248872981430009856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * (2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 : Int) = (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * 1 * 5148835699114759411357709944003111399496863925552680325513056950104699666033422068961508130471959248633335350652854489280097423531733062755248872981430009856 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2)))) = N3.frac (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625) (2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G003082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G003082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G003082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1169352635347 : Int) * 549755813888 - (584676317673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G003082P00LogUp - q11EdgeS004G003082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1169352635346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (584676317673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1169352635346 : Int) = (1 : Int) * 1099511627776 * (584676317673 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G003082P00LogUp - q11EdgeS004G003082P00LogDown) / q11EdgeS004G003082P00LogDown) = N3.frac (1) (1169352635346) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((170909478475102489450170178752091606855165838960684944430390580813787618157894297553690843528549983339270199230764156029319791789672760 : Int) * 2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 - (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * 2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573) * (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 : Int) = (1743977707088309364051051674841932494360139890019365180168322052371069633356433751675070923819296088146564254462522684060989573098672145877789064247202597085 : Int) * 2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 * 2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) = N3.frac (1743977707088309364051051674841932494360139890019365180168322052371069633356433751675070923819296088146564254462522684060989573098672145877789064247202597085) (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G003082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1743977707088309364051051674841932494360139890019365180168322052371069633356433751675070923819296088146564254462522684060989573098672145877789064247202597085 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208) * (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 : Int) = (19551223819338800218335093818020370156915307305091640299801780474469348039337934116602996180051899306699628226592787830603900777961855394291009497630657688961670688001356161 : Int) * 28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogK : Rat) * L2.lo)) = N3.frac (19551223819338800218335093818020370156915307305091640299801780474469348039337934116602996180051899306699628226592787830603900777961855394291009497630657688961670688001356161) (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9439532115043725587489134897339037565744250530179913930107271075191949387727940459762764905865258622494448142863566563680178609808177281717956267132621684736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((170909478475102489450170178752091606855165838960684944430390580813787618157894297553690843528549983339270199230764156029319791789672760 : Int) * 2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 + (114827657769814678582456191084356530952518182791558330981323664706328898807510235258503706133080948255732216051790964623647027779541015625 : Int) * 2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573) * (9439532115043725587489134897339037565744250530179913930107271075191949387727940459762764905865258622494448142863566563680178609808177281717956267132621684736 : Int) = (581325902362769788859086715259285141058058697958402953707907357928450971648518125071435565861507087944548596463434515229032775412691122532674558465701646945 : Int) * 2775216972568924720692379723652422916635571463127388133794029924060358893829757659153671305218420250473998168413422290163700127347066573 * 2574417849557379705678854972001555699748431962776340162756528475052349833016711034480754065235979624316667675326427244640048711765866531377624436490715004928 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) = N3.frac (581325902362769788859086715259285141058058697958402953707907357928450971648518125071435565861507087944548596463434515229032775412691122532674558465701646945) (9439532115043725587489134897339037565744250530179913930107271075191949387727940459762764905865258622494448142863566563680178609808177281717956267132621684736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9439532115043725587489134897339037565744250530179913930107271075191949387727940459762764905865258622494448142863566563680178609808177281717956267132621684736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1169352635346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((581325902362769788859086715259285141058058697958402953707907357928450971648518125071435565861507087944548596463434515229032775412691122532674558465701646945 : Int) * 1169352635346 + (1 : Int) * 9439532115043725587489134897339037565744250530179913930107271075191949387727940459762764905865258622494448142863566563680178609808177281717956267132621684736) * (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 : Int) = (1743977707112526694600600154984224348409986987280894120876159918949124507933764366282794916683280442590210612984096461256265663774460444745059482223913416483 : Int) * 9439532115043725587489134897339037565744250530179913930107271075191949387727940459762764905865258622494448142863566563680178609808177281717956267132621684736 * 1169352635346 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogUp - q11EdgeS004G003082P00LogDown) / q11EdgeS004G003082P00LogDown)) = N3.frac (1743977707112526694600600154984224348409986987280894120876159918949124507933764366282794916683280442590210612984096461256265663774460444745059482223913416483) (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G003082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1743977707112526694600600154984224348409986987280894120876159918949124507933764366282794916683280442590210612984096461256265663774460444745059482223913416483 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208) * (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 : Int) = (19551223819350347941440612956753544579930320955339959528022864768673647183204460835247555892075802198431950417810575253227650882643332797096982307248444040684534713881595519 : Int) * 28318596345131176762467404692017112697232751590539741790321813225575848163183821379288294717595775867483344428590699691040535829424531845153868801397865054208 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogUp - q11EdgeS004G003082P00LogDown) / q11EdgeS004G003082P00LogDown)) + ((q11EdgeS004G003082P00LogK : Rat) * L2.hi)) = N3.frac (19551223819350347941440612956753544579930320955339959528022864768673647183204460835247555892075802198431950417810575253227650882643332797096982307248444040684534713881595519) (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1591959298263 : Int) * 13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 ≤ (19551223819338800218335093818020370156915307305091640299801780474469348039337934116602996180051899306699628226592787830603900777961855394291009497630657688961670688001356161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3073241627535884533634870865296204476373952401243621399629917897161799342467190802192322630721788770280050035754611928021073400953575034095758733394893436836944676636327936 rfl
  have hInt114 : (19551223819338800218335093818020370156915307305091640299801780474469348039337934116602996180051899306699628226592787830603900777961855394291009497630657688961670688001356161 : Int) * 1099511627776 < ((1591959298263 : Int)+1) * 13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10430117377977867813580497735557292407606203348334731428549352477887719320549996974033861602750928451687334506992265594943659641489000346779766169615410563163055323363672063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogK : Rat) * L2.lo))) = N3.frac (1591959298263) 1099511627776 := root129_rdn_cert (1591959298263 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1591959298265 : Int)-1) * 13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 < (19551223819350347941440612956753544579930320955339959528022864768673647183204460835247555892075802198431950417810575253227650882643332797096982307248444040684534713881595519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2266738450878006224453682645409963863782817881109697695727681892040279575725820360197406306408136486669246267186860800837957514266993451268653814987276569131512423717535743 rfl
  have hInt118 : (19551223819350347941440612956753544579930320955339959528022864768673647183204460835247555892075802198431950417810575253227650882643332797096982307248444040684534713881595519 : Int) * 1099511627776 ≤ (1591959298265 : Int) * 13503359005513752347215368600853496883980155749578352828179270375049518663017187776226184233472717221967384542746877522964733042442575380875524903010304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11236620554635746122761685955443533020197337868468655132451588483009239087291367416028777927064580735298138275560016722126775528175581929606871088023027430868487576282464256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogUp - q11EdgeS004G003082P00LogDown) / q11EdgeS004G003082P00LogDown)) + ((q11EdgeS004G003082P00LogK : Rat) * L2.hi))) = N3.frac (1591959298265) 1099511627776 := root129_rup_cert (1591959298265 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G003082P00LogPositive.lo = N3.frac (1591959298263) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G003082P00LogPositive.hi = N3.frac (1591959298265) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1591959298263 : Int) * 1099511627776 = (1591959298263 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogK : Rat) * L2.lo))) = q11EdgeS004G003082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1591959298265 : Int) * 1099511627776 = (1591959298265 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G003082P00LogY * q11EdgeS004G003082P00LogP6) / ((1 : Rat) - (q11EdgeS004G003082P00LogY ^ 2))))) + ((q11EdgeS004G003082P00LogUp - q11EdgeS004G003082P00LogDown) / q11EdgeS004G003082P00LogDown)) + ((q11EdgeS004G003082P00LogK : Rat) * L2.hi))) = q11EdgeS004G003082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G003082P00LogValue : QI := ⟨((1591959298263 : Rat) / 1099511627776), ((1591959298265 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P00LogValue_exact : logI q11EdgeS004G003082P00LogArgument = q11EdgeS004G003082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P00LogArgument q11EdgeS004G003082P00LogK q11EdgeS004G003082P00LogPositive q11EdgeS004G003082P00LogValue q11EdgeS004G003082P00LogK_exact q11EdgeS004G003082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P00LogArgument = N3.frac (196559937903467988564485371498791302385681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (196559937903467988564485371498791302385681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196559937903467988564485371498791302385680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P00LogPositive.lo = N3.frac (1591959298263) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G003082P00LogPositive.hi = N3.frac (1591959298265) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082P00LogValue.lo = N3.frac (1591959298263) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G003082P00LogValue.hi = N3.frac (1591959298265) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1591959298263 : Int) * 1099511627776 = (1591959298263 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G003082P00LogPositive.lo = q11EdgeS004G003082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591959298265 : Int) * 1099511627776 = (1591959298265 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082P00LogPositive.hi = q11EdgeS004G003082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P00AtanMagnitude : Rat := ((47255064389316587551 : Rat) / 13914912490000000000)
def q11EdgeS004G003082P00AtanReduced : Rat := ((13914912490000000000 : Rat) / 47255064389316587551)
def q11EdgeS004G003082P00AtanRatio : Rat := ((8404585570683412449 : Rat) / 202935170047266350204)
def q11EdgeS004G003082P00AtanDown : Rat := ((45536412241 : Rat) / 1099511627776)
def q11EdgeS004G003082P00AtanUp : Rat := ((22768206121 : Rat) / 549755813888)
def q11EdgeS004G003082P00AtanIndex : Nat := 1
theorem q11EdgeS004G003082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P00AtanArgument = q11EdgeS004G003082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P00AtanArgument = N3.frac (47255064389316587551) (13914912490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13914912490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13914912489999999999 rfl
  have hInt5 : (0 : Int) * 13914912490000000000 ≤ (47255064389316587551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47255064389316587551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P00AtanMagnitude = N3.frac (47255064389316587551) (13914912490000000000) := rfl
  have hInt8 : (13914912490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13914912490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47255064389316587551 : Int) * 13914912490000000000 = (47255064389316587551 : Int) * 13914912490000000000 := rfl
  have hBridge11 : q11EdgeS004G003082P00AtanArgument = q11EdgeS004G003082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P00AtanMagnitude = q11EdgeS004G003082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P00AtanMagnitude = N3.frac (47255064389316587551) (13914912490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13914912490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13914912489999999999 rfl
  have hInt5 : (1 : Int) * 13914912490000000000 < (47255064389316587551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33340151899316587550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13914912490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13914912490000000000 * (47255064389316587551 : Int) = (13914912490000000000 : Int) * 1 * (47255064389316587551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P00AtanMagnitude) = N3.frac (13914912490000000000) (47255064389316587551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P00AtanReduced = N3.frac (13914912490000000000) (47255064389316587551) := rfl
  have hInt14 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13914912490000000000 : Int) * 47255064389316587551 = (13914912490000000000 : Int) * 47255064389316587551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P00AtanMagnitude) = q11EdgeS004G003082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P00AtanIndex_exact : atIdx q11EdgeS004G003082P00AtanReduced = q11EdgeS004G003082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P00AtanReduced = N3.frac (13914912490000000000) (47255064389316587551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (47255064389316587551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47255064389316587550 rfl
  have hInt12 : (1 : Int) * 47255064389316587551 ≤ (13914912490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64064235530683412449 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (47255064389316587551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47255064389316587550 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (13914912490000000000 : Int) * 8 < (3 : Int) * 47255064389316587551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30445893247949762652 rfl
  have hBridge25 : q11EdgeS004G003082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082P00AtanIndex]
theorem q11EdgeS004G003082P00AtanRatio_exact : (q11EdgeS004G003082P00AtanReduced - (q11EdgeS004G003082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P00AtanReduced * ((q11EdgeS004G003082P00AtanIndex : Rat) / 4)) = q11EdgeS004G003082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P00AtanReduced = N3.frac (13914912490000000000) (47255064389316587551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189020257557266350204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13914912490000000000 : Int) * 4 - (1 : Int) * 47255064389316587551) * (189020257557266350204 : Int) = (8404585570683412449 : Int) * 47255064389316587551 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082P00AtanReduced - ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8404585570683412449) (189020257557266350204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13914912490000000000 : Int) * (1 : Int) * (47255064389316587551 : Int) = (3478728122500000000 : Int) * 47255064389316587551 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082P00AtanReduced * ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3478728122500000000) (47255064389316587551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 47255064389316587551 + (3478728122500000000 : Int) * 1) * (47255064389316587551 : Int) = (50733792511816587551 : Int) * 1 * 47255064389316587551 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P00AtanReduced * ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (50733792511816587551) (47255064389316587551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (189020257557266350204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47255064389316587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202935170047266350204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50733792511816587551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8404585570683412449 : Int) * 47255064389316587551 * (202935170047266350204 : Int) = (8404585570683412449 : Int) * 189020257557266350204 * (50733792511816587551 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P00AtanReduced - ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P00AtanReduced * ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8404585570683412449) (202935170047266350204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P00AtanRatio = N3.frac (8404585570683412449) (202935170047266350204) := rfl
  have hInt35 : (202935170047266350204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (202935170047266350204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8404585570683412449 : Int) * 202935170047266350204 = (8404585570683412449 : Int) * 202935170047266350204 := rfl
  have hBridge38 : ((q11EdgeS004G003082P00AtanReduced - ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P00AtanReduced * ((q11EdgeS004G003082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P00AtanDown_exact : rdn q11EdgeS004G003082P00AtanRatio = q11EdgeS004G003082P00AtanDown := by
  have hBridge1 : q11EdgeS004G003082P00AtanRatio = N3.frac (8404585570683412449) (202935170047266350204) := rfl
  have hInt2 : 0 < (202935170047266350204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45536412241 : Int) * 202935170047266350204 ≤ (8404585570683412449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135044748545554136260 rfl
  have hInt4 : (8404585570683412449 : Int) * 1099511627776 < ((45536412241 : Int)+1) * 202935170047266350204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67890421501712213943 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P00AtanRatio) = N3.frac (45536412241) 1099511627776 := root129_rdn_cert (45536412241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45536412241 : Int) * 1099511627776 = (45536412241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P00AtanRatio) = q11EdgeS004G003082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P00AtanUp_exact : rup q11EdgeS004G003082P00AtanRatio = q11EdgeS004G003082P00AtanUp := by
  have hBridge1 : q11EdgeS004G003082P00AtanRatio = N3.frac (8404585570683412449) (202935170047266350204) := rfl
  have hInt2 : 0 < (202935170047266350204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45536412242 : Int)-1) * 202935170047266350204 < (8404585570683412449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135044748545554136259 rfl
  have hInt4 : (8404585570683412449 : Int) * 1099511627776 ≤ (45536412242 : Int) * 202935170047266350204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67890421501712213944 rfl
  have hBridge5 : (rup q11EdgeS004G003082P00AtanRatio) = N3.frac (45536412242) 1099511627776 := root129_rup_cert (45536412242 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P00AtanUp = N3.frac (22768206121) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45536412242 : Int) * 549755813888 = (22768206121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P00AtanRatio) = q11EdgeS004G003082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P00AtanH0 : Rat := ((8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G003082P00AtanH1 : Rat := ((2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G003082P00AtanH2 : Rat := ((1222926907694440194420344534200886569728606150698552514268990845594832371493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G003082P00AtanH3 : Rat := ((144495910447385252769769447220718350711586735616255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G003082P00AtanH4 : Rat := ((13279521932202880269989207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G003082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P00AtanP1 : Rat := ((2073564839782294642081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082P00AtanP2 : Rat := ((4299671144781373248726487686946639896010561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082P00AtanP3 : Rat := ((8915646908445143609967194312227147631686290895459855877291017441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082P00AtanP4 : Rat := ((18487171953265564757096171865896931648962330497652955633696369277622577743883423534721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082P00AtanP5 : Rat := ((38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082P00AtanP6 : Rat := ((79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082P00AtanH6_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 6 0 = q11EdgeS004G003082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P00AtanH5_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 5 1 = q11EdgeS004G003082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2073564839782294642081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH6)) = q11EdgeS004G003082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P00AtanDown ^ 2) 5 0 q11EdgeS004G003082P00AtanH6 q11EdgeS004G003082P00AtanH5 q11EdgeS004G003082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f3b5895779a93293 : q11EdgeS004G003082P00AtanH4 = N3.frac (13279521932202880269989207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanH4_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 4 2 = q11EdgeS004G003082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH4 = N3.frac (13279521932202880269989207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3b5895779a93293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2073564839782294642081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2073564839782294642081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH5) = N3.frac (-2073564839782294642081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2073564839782294642081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279521932202880269989207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH5)) = N3.frac (13279521932202880269989207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279521932202880269989207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279521932202880269989207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH5)) = q11EdgeS004G003082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P00AtanDown ^ 2) 4 1 q11EdgeS004G003082P00AtanH5 q11EdgeS004G003082P00AtanH4 q11EdgeS004G003082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_beabcf2a76737516 : q11EdgeS004G003082P00AtanH3 = N3.frac (144495910447385252769769447220718350711586735616255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanH3_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 3 3 = q11EdgeS004G003082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH3 = N3.frac (144495910447385252769769447220718350711586735616255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_beabcf2a76737516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P00AtanH4 = N3.frac (13279521932202880269989207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3b5895779a93293
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2073564839782294642081 : Int) * (13279521932202880269989207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27535949767733733199335888313381176335798019767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH4) = N3.frac (-27535949767733733199335888313381176335798019767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27535949767733733199335888313381176335798019767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144495910447385252769769447220718350711586735616255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH4)) = N3.frac (144495910447385252769769447220718350711586735616255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144495910447385252769769447220718350711586735616255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144495910447385252769769447220718350711586735616255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH4)) = q11EdgeS004G003082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P00AtanDown ^ 2) 3 2 q11EdgeS004G003082P00AtanH4 q11EdgeS004G003082P00AtanH3 q11EdgeS004G003082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9bbdff4513d16874 : q11EdgeS004G003082P00AtanH2 = N3.frac (1222926907694440194420344534200886569728606150698552514268990845594832371493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanH2_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 2 4 = q11EdgeS004G003082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH2 = N3.frac (1222926907694440194420344534200886569728606150698552514268990845594832371493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9bbdff4513d16874
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P00AtanH3 = N3.frac (144495910447385252769769447220718350711586735616255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_beabcf2a76737516
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2073564839782294642081 : Int) * (144495910447385252769769447220718350711586735616255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-299621639396029196176126762791192347968037967250284741856450380190626655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH3) = N3.frac (-299621639396029196176126762791192347968037967250284741856450380190626655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-299621639396029196176126762791192347968037967250284741856450380190626655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222926907694440194420344534200886569728606150698552514268990845594832371493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH3)) = N3.frac (1222926907694440194420344534200886569728606150698552514268990845594832371493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222926907694440194420344534200886569728606150698552514268990845594832371493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222926907694440194420344534200886569728606150698552514268990845594832371493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH3)) = q11EdgeS004G003082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P00AtanDown ^ 2) 2 3 q11EdgeS004G003082P00AtanH3 q11EdgeS004G003082P00AtanH2 q11EdgeS004G003082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f8efa3c1e15d63b : q11EdgeS004G003082P00AtanH1 = N3.frac (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanH1_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 1 5 = q11EdgeS004G003082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH1 = N3.frac (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f8efa3c1e15d63b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P00AtanH2 = N3.frac (1222926907694440194420344534200886569728606150698552514268990845594832371493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9bbdff4513d16874
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2073564839782294642081 : Int) * (1222926907694440194420344534200886569728606150698552514268990845594832371493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2535818237418878910484396629192514834263946708986373579750964492713165284538545660227308862596933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH2) = N3.frac (-2535818237418878910484396629192514834263946708986373579750964492713165284538545660227308862596933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2535818237418878910484396629192514834263946708986373579750964492713165284538545660227308862596933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH2)) = N3.frac (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH2)) = q11EdgeS004G003082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P00AtanDown ^ 2) 1 4 q11EdgeS004G003082P00AtanH2 q11EdgeS004G003082P00AtanH1 q11EdgeS004G003082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_858a3d1ad4d5002c : q11EdgeS004G003082P00AtanH0 = N3.frac (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanH0_exact : hsum (-q11EdgeS004G003082P00AtanDown ^ 2) 0 6 = q11EdgeS004G003082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge8 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (-2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P00AtanH0 = N3.frac (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_858a3d1ad4d5002c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P00AtanH1 = N3.frac (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f8efa3c1e15d63b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2073564839782294642081 : Int) * (2464529208251232266255765673996640177531859776612947575709082092541950617992101289616293901549148347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5110361112846251900597309940280322378206589591541833147060349558269285959308893792054610472987918802272265190546737790107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH1) = N3.frac (-5110361112846251900597309940280322378206589591541833147060349558269285959308893792054610472987918802272265190546737790107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5110361112846251900597309940280322378206589591541833147060349558269285959308893792054610472987918802272265190546737790107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH1)) = N3.frac (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P00AtanDown ^ 2)) * q11EdgeS004G003082P00AtanH1)) = q11EdgeS004G003082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P00AtanDown ^ 2) 0 5 q11EdgeS004G003082P00AtanH1 q11EdgeS004G003082P00AtanH0 q11EdgeS004G003082P00AtanH1_exact hBridge33
theorem q11EdgeS004G003082P00AtanP0_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91e909548fc0b53f : q11EdgeS004G003082P00AtanP1 = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanP1_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP1 = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91e909548fc0b53f
  have hBridge2 : q11EdgeS004G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge10 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2073564839782294642081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00AtanP0 * (q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2073564839782294642081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2073564839782294642081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P00AtanP0 * (q11EdgeS004G003082P00AtanDown ^ 2)) = q11EdgeS004G003082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00AtanDown ^ 2) 0 q11EdgeS004G003082P00AtanP0 q11EdgeS004G003082P00AtanP1 q11EdgeS004G003082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_120cbf14bd0156f4 : q11EdgeS004G003082P00AtanP2 = N3.frac (4299671144781373248726487686946639896010561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanP2_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP2 = N3.frac (4299671144781373248726487686946639896010561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_120cbf14bd0156f4
  have hBridge2 : q11EdgeS004G003082P00AtanP1 = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91e909548fc0b53f
  have hBridge3 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge10 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2073564839782294642081 : Int) * (2073564839782294642081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4299671144781373248726487686946639896010561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00AtanP1 * (q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (4299671144781373248726487686946639896010561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4299671144781373248726487686946639896010561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4299671144781373248726487686946639896010561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P00AtanP1 * (q11EdgeS004G003082P00AtanDown ^ 2)) = q11EdgeS004G003082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00AtanDown ^ 2) 1 q11EdgeS004G003082P00AtanP1 q11EdgeS004G003082P00AtanP2 q11EdgeS004G003082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7533b354c9988841 : q11EdgeS004G003082P00AtanP3 = N3.frac (8915646908445143609967194312227147631686290895459855877291017441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanP3_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP3 = N3.frac (8915646908445143609967194312227147631686290895459855877291017441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7533b354c9988841
  have hBridge2 : q11EdgeS004G003082P00AtanP2 = N3.frac (4299671144781373248726487686946639896010561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_120cbf14bd0156f4
  have hBridge3 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge10 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4299671144781373248726487686946639896010561 : Int) * (2073564839782294642081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8915646908445143609967194312227147631686290895459855877291017441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00AtanP2 * (q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (8915646908445143609967194312227147631686290895459855877291017441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8915646908445143609967194312227147631686290895459855877291017441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8915646908445143609967194312227147631686290895459855877291017441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P00AtanP2 * (q11EdgeS004G003082P00AtanDown ^ 2)) = q11EdgeS004G003082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00AtanDown ^ 2) 2 q11EdgeS004G003082P00AtanP2 q11EdgeS004G003082P00AtanP3 q11EdgeS004G003082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b849219b41a6813 : q11EdgeS004G003082P00AtanP4 = N3.frac (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanP4_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP4 = N3.frac (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b849219b41a6813
  have hBridge2 : q11EdgeS004G003082P00AtanP3 = N3.frac (8915646908445143609967194312227147631686290895459855877291017441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7533b354c9988841
  have hBridge3 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge10 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8915646908445143609967194312227147631686290895459855877291017441 : Int) * (2073564839782294642081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00AtanP3 * (q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P00AtanP3 * (q11EdgeS004G003082P00AtanDown ^ 2)) = q11EdgeS004G003082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00AtanDown ^ 2) 3 q11EdgeS004G003082P00AtanP3 q11EdgeS004G003082P00AtanP4 q11EdgeS004G003082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_acb296ec76f4da0f : q11EdgeS004G003082P00AtanP5 = N3.frac (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanP5_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP5 = N3.frac (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_acb296ec76f4da0f
  have hBridge2 : q11EdgeS004G003082P00AtanP4 = N3.frac (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b849219b41a6813
  have hBridge3 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge10 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18487171953265564757096171865896931648962330497652955633696369277622577743883423534721 : Int) * (2073564839782294642081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00AtanP4 * (q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P00AtanP4 * (q11EdgeS004G003082P00AtanDown ^ 2)) = q11EdgeS004G003082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00AtanDown ^ 2) 4 q11EdgeS004G003082P00AtanP4 q11EdgeS004G003082P00AtanP5 q11EdgeS004G003082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b66ab06a7e7f91ac : q11EdgeS004G003082P00AtanP6 = N3.frac (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanP6_exact : (q11EdgeS004G003082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P00AtanP6 = N3.frac (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b66ab06a7e7f91ac
  have hBridge2 : q11EdgeS004G003082P00AtanP5 = N3.frac (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_acb296ec76f4da0f
  have hBridge3 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45536412241 : Int) * (45536412241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2073564839782294642081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P00AtanDown ^ 2) = (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanDown) := pow_two q11EdgeS004G003082P00AtanDown
  have hBridge10 : (q11EdgeS004G003082P00AtanDown ^ 2) = N3.frac (2073564839782294642081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38334349749300841876061984363419778140001681429791648298172804474052280469327573335298440576002496571194401 : Int) * (2073564839782294642081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P00AtanP5 * (q11EdgeS004G003082P00AtanDown ^ 2)) = N3.frac (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P00AtanP5 * (q11EdgeS004G003082P00AtanDown ^ 2)) = q11EdgeS004G003082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P00AtanDown ^ 2) 5 q11EdgeS004G003082P00AtanP5 q11EdgeS004G003082P00AtanP6 q11EdgeS004G003082P00AtanP5_exact hBridge19
def q11EdgeS004G003082P00AtanSeries : QI := ⟨((6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799 : Rat) / (45045 * 2 ^ 520)), ((6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G003082P00AtanShifted : QI := ⟨((4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G003082P00AtanPositive : QI := ⟨((18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G003082P00AtanValue : QI := ⟨((1412241533387 : Rat) / 1099511627776), ((1412241533389 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a72400ca758cdec0 : q11EdgeS004G003082P00AtanSeries.lo = N3.frac (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97b780aa2706bfe8 : q11EdgeS004G003082P00AtanSeries.hi = N3.frac (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanSeries_exact : atser q11EdgeS004G003082P00AtanRatio = q11EdgeS004G003082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P00AtanRatio q11EdgeS004G003082P00AtanDown q11EdgeS004G003082P00AtanUp q11EdgeS004G003082P00AtanH0 q11EdgeS004G003082P00AtanP6 q11EdgeS004G003082P00AtanSeries
    q11EdgeS004G003082P00AtanDown_exact q11EdgeS004G003082P00AtanUp_exact q11EdgeS004G003082P00AtanH0_exact q11EdgeS004G003082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P00AtanDown = N3.frac (45536412241) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082P00AtanUp = N3.frac (22768206121) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G003082P00AtanH0 = N3.frac (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_858a3d1ad4d5002c
  have hBridge7 : q11EdgeS004G003082P00AtanP6 = N3.frac (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b66ab06a7e7f91ac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45536412241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45536412241 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45536412241 : Int) * (8942385466458292011257162621050155822174223982561717638811174320855074724329045845599666538642689667123132225695023326757733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (407204151018571863257363169776115959855811752194199169625946775031769886263906863755414851355767073283150013536400434949351375822609653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanH0) = N3.frac (407204151018571863257363169776115959855811752194199169625946775031769886263906863755414851355767073283150013536400434949351375822609653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45536412241 : Int) * (79488759796067446963838100735980936367640399982884252289802357139238823471280798242703244631011257039968090680191392664966188481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) = N3.frac (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) / (13 : Rat)) = N3.frac (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((407204151018571863257363169776115959855811752194199169625946775031769886263906863755414851355767073283150013536400434949351375822609653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanH0) - ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) / (13 : Rat))) = N3.frac (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((407204151018571863257363169776115959855811752194199169625946775031769886263906863755414851355767073283150013536400434949351375822609653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3619632934599554355585735574696113419954062386066746656455488335105888502540069053047283317745998533283600390698865349171803956997321595921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6399634956267880941133117689615473297751051188412369222030768901015502780144633805254799741989665071516816181149078371407974924656337549603896085365128941986329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanH0) + ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) / (13 : Rat))) = N3.frac (6399634956267880941133117689615473297751051188412369222030768901015502780144633805254799741989665071516816181149078371407974924656337549603896085365128941986329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22768206121 : Int) * 1099511627776 - (45536412241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G003082P00AtanUp - q11EdgeS004G003082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6399634956267880941133117689615473297751051188412369222030768901015502780144633805254799741989665071516816181149078371407974924656337549603896085365128941986329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanH0) + ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P00AtanUp - q11EdgeS004G003082P00AtanDown)) = N3.frac (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082P00AtanSeries.lo = N3.frac (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a72400ca758cdec0
  have hBridge52 : q11EdgeS004G003082P00AtanSeries.hi = N3.frac (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97b780aa2706bfe8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanH0) - ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) / (13 : Rat))) = q11EdgeS004G003082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanH0) + ((q11EdgeS004G003082P00AtanDown * q11EdgeS004G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P00AtanUp - q11EdgeS004G003082P00AtanDown)) = q11EdgeS004G003082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f548696925a9e952 : q11EdgeS004G003082P00AtanShifted.lo = N3.frac (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1414cba274cc76d6 : q11EdgeS004G003082P00AtanShifted.hi = N3.frac (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanShifted_exact : atanS q11EdgeS004G003082P00AtanReduced = q11EdgeS004G003082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P00AtanReduced q11EdgeS004G003082P00AtanRatio q11EdgeS004G003082P00AtanIndex q11EdgeS004G003082P00AtanSeries q11EdgeS004G003082P00AtanShifted
    q11EdgeS004G003082P00AtanIndex_exact q11EdgeS004G003082P00AtanRatio_exact q11EdgeS004G003082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P00AtanSeries.lo = N3.frac (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a72400ca758cdec0
  have hBridge9 : q11EdgeS004G003082P00AtanSeries.hi = N3.frac (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97b780aa2706bfe8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6399634956267880916049061452840561613541903655768303221749116565572948450908099642970992419386986533899142789169308535752624217113200679843294663373690282253799 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082P00AtanSeries.lo) = N3.frac (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6399634956408500104582101559678057344967084364654814825367112526505953505390958675229936084347984259929311176989972775520338685984663003668369626176750782964249 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082P00AtanSeries.hi) = N3.frac (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P00AtanShifted.lo = N3.frac (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f548696925a9e952
  have hBridge21 : q11EdgeS004G003082P00AtanShifted.hi = N3.frac (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1414cba274cc76d6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082P00AtanSeries.lo) = q11EdgeS004G003082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082P00AtanSeries.hi) = q11EdgeS004G003082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51dae88cce212eb8 : q11EdgeS004G003082P00AtanPositive.lo = N3.frac (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_889f4f32dc085cb8 : q11EdgeS004G003082P00AtanPositive.hi = N3.frac (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P00AtanPositive_exact : atanP q11EdgeS004G003082P00AtanMagnitude = q11EdgeS004G003082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P00AtanMagnitude q11EdgeS004G003082P00AtanReduced q11EdgeS004G003082P00AtanShifted q11EdgeS004G003082P00AtanPositive
    q11EdgeS004G003082P00AtanReduced_exact q11EdgeS004G003082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P00AtanMagnitude = N3.frac (47255064389316587551) (13914912490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13914912490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13914912489999999999 rfl
  have hInt7 : (1 : Int) * 13914912490000000000 < (47255064389316587551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33340151899316587550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P00AtanShifted.lo = N3.frac (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f548696925a9e952
  have hBridge24 : q11EdgeS004G003082P00AtanShifted.hi = N3.frac (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1414cba274cc76d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4222524195642741760693637059323706776338246158446781657961111984468411945841690405871123357422259919593324665543732339180808489629156705022695835039300537743040670281268473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P00AtanShifted.hi) = N3.frac (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4222524195629331269814362222074134113409041176606539943379632180045274257524483771466182136408509352834403129400023207921208157252858603685705752989691569300983308954633753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P00AtanShifted.lo) = N3.frac (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P00AtanPositive.lo = N3.frac (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51dae88cce212eb8
  have hBridge46 : q11EdgeS004G003082P00AtanPositive.hi = N3.frac (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_889f4f32dc085cb8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P00AtanShifted.hi) = q11EdgeS004G003082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P00AtanShifted.lo) = q11EdgeS004G003082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P00AtanValue_exact : atanI q11EdgeS004G003082P00AtanArgument = q11EdgeS004G003082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P00AtanArgument q11EdgeS004G003082P00AtanMagnitude q11EdgeS004G003082P00AtanPositive q11EdgeS004G003082P00AtanValue
    q11EdgeS004G003082P00AtanMagnitude_exact q11EdgeS004G003082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P00AtanArgument = N3.frac (47255064389316587551) (13914912490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13914912490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13914912489999999999 rfl
  have hInt7 : (0 : Int) * 13914912490000000000 ≤ (47255064389316587551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47255064389316587551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P00AtanPositive.lo = N3.frac (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51dae88cce212eb8
  have hBridge10 : q11EdgeS004G003082P00AtanPositive.hi = N3.frac (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_889f4f32dc085cb8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1412241533387 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13520364068844107697134259518092728490066257356059119172724892148157006645741224584254788567421220795047142428164170982628457844106189162746795287378111299272957197164899991552 rfl
  have hInt13 : (18938848782817755169279331568541691680591186655485144899926670342204205208343011246737482590277627431893352160454120755229420725830575390384407936939314406400444249450877539127 : Int) * 1099511627776 < ((1412241533387 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1224623924424063356340153471267191891093606740341866171502593819432028040163631948216901563460814480839026640488423357232561288004751590261923065148232892727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P00AtanPositive.lo) = N3.frac (1412241533387) 1099511627776 := root129_rdn_cert (1412241533387 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1412241533389 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13520366812584043200494276331894232773125101973552390850215584434802990691079904634751829419892035377012923597156858288816377762377381982259328502663026624413317128443444330495 rfl
  have hInt17 : (18938848782831165660232331345757605198787763702272186216413949467109347823381355310980368984720902281314632147252240062868451903550136463420703114649478078607545202540143979721 : Int) * 1099511627776 ≤ (1412241533389 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1224621180684127852980136657465687608034762122848594494011901532786043994824951897719860710989999898873245471495736051044641369733558770749389849863317567586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G003082P00AtanPositive.hi) = N3.frac (1412241533389) 1099511627776 := root129_rup_cert (1412241533389 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P00AtanValue.lo = N3.frac (1412241533387) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082P00AtanValue.hi = N3.frac (1412241533389) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1412241533387 : Int) * 1099511627776 = (1412241533387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P00AtanPositive.lo) = q11EdgeS004G003082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1412241533389 : Int) * 1099511627776 = (1412241533389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P00AtanPositive.hi) = q11EdgeS004G003082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P00 : EV := ⟨⟨((222234719903 : Rat) / 1099511627776), ((222234719907 : Rat) / 1099511627776)⟩, ⟨((1591959298263 : Rat) / 2199023255552), ((1591959298265 : Rat) / 2199023255552)⟩, ⟨((1412241533387 : Rat) / 1099511627776), ((1412241533389 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082P00AtU_exact : edge q11EdgeS004G003082P00U q11EdgeS004G003082Y = q11EdgeS004G003082P00 := by
  refine q11Edge082_exact q11EdgeS004G003082P00U q11EdgeS004G003082Y q11EdgeS004G003082P00LogArgument q11EdgeS004G003082P00AtanArgument q11EdgeS004G003082P00LogValue q11EdgeS004G003082P00AtanValue q11EdgeS004G003082P00
    q11EdgeS004G003082P00LogArgument_exact q11EdgeS004G003082P00AtanArgument_exact q11EdgeS004G003082P00LogValue_exact q11EdgeS004G003082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P00U = N3.frac (425295579503849287959) (214953574453150205000) := rfl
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
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (425295579503849287959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425295579503849287959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P00LogValue.lo = N3.frac (1591959298263) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G003082P00LogValue.hi = N3.frac (1591959298265) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1591959298263 : Int) * (2199023255552 : Int) = (1591959298263 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) = N3.frac (1591959298263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1591959298265 : Int) * (2199023255552 : Int) = (1591959298265 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) = N3.frac (1591959298265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P00AtanValue.lo = N3.frac (1412241533387) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082P00AtanValue.hi = N3.frac (1412241533389) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1591959298263 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-607063957289 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) - (1 : Rat)) = N3.frac (-607063957289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (425295579503849287959 : Int) * (-607063957289 : Int) * (472687909086505581901156188160000 : Int) = (-258181617511125267956635437983151 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) - (1 : Rat))) = N3.frac (-258181617511125267956635437983151) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1412241533387 : Int) * (369287428973832485860278272 : Int) = (276345244010018226144796875 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.lo) = N3.frac (276345244010018226144796875) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258181617511125267956635437983151 : Int) * 369287428973832485860278272 + (276345244010018226144796875 : Int) * 472687909086505581901156188160000) * (472687909086505581901156188160000 : Int) = (95540294821698061508704562016849 : Int) * 472687909086505581901156188160000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.lo)) = N3.frac (95540294821698061508704562016849) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1591959298265 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-607063957287 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) - (1 : Rat)) = N3.frac (-607063957287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (425295579503849287959 : Int) * (-607063957287 : Int) * (472687909086505581901156188160000 : Int) = (-258181617510274676797627739407233 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) - (1 : Rat))) = N3.frac (-258181617510274676797627739407233) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1412241533389 : Int) * (369287428973832485860278272 : Int) = (276345244010409583058578125 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.hi) = N3.frac (276345244010409583058578125) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258181617510274676797627739407233 : Int) * 369287428973832485860278272 + (276345244010409583058578125 : Int) * 472687909086505581901156188160000) * (472687909086505581901156188160000 : Int) = (95540294823049589517352260592767 : Int) * 472687909086505581901156188160000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.hi)) = N3.frac (95540294823049589517352260592767) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (472687909086505581901156188160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (222234719903 : Int) * 472687909086505581901156188160000 ≤ (95540294821698061508704562016849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229882702970051668630020579917824 rfl
  have hInt80 : (95540294821698061508704562016849 : Int) * 1099511627776 < ((222234719903 : Int)+1) * 472687909086505581901156188160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242805206116453913271135608242175 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.lo))) = N3.frac (222234719903) 1099511627776 := root129_rdn_cert (222234719903 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (472687909086505581901156188160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((222234719907 : Int)-1) * 472687909086505581901156188160000 < (95540294823049589517352260592767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297839736483621788650349308936191 rfl
  have hInt84 : (95540294823049589517352260592767 : Int) * 1099511627776 ≤ (222234719907 : Int) * 472687909086505581901156188160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174848172602883793250806879223808 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.hi))) = N3.frac (222234719907) 1099511627776 := root129_rup_cert (222234719907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P00.g.lo = N3.frac (222234719903) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (222234719903 : Int) * 1099511627776 = (222234719903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.lo))) = q11EdgeS004G003082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P00.g.hi = N3.frac (222234719907) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (222234719907 : Int) * 1099511627776 = (222234719907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P00AtanValue.hi))) = q11EdgeS004G003082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P00.l.lo = N3.frac (1591959298263) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1591959298263 : Int) * 2199023255552 = (1591959298263 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.lo) = q11EdgeS004G003082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P00.l.hi = N3.frac (1591959298265) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1591959298265 : Int) * 2199023255552 = (1591959298265 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P00LogValue.hi) = q11EdgeS004G003082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P00.a.lo = N3.frac (1412241533387) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1412241533387 : Int) * 1099511627776 = (1412241533387 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082P00AtanValue.lo = q11EdgeS004G003082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P00.a.hi = N3.frac (1412241533389) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1412241533389 : Int) * 1099511627776 = (1412241533389 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082P00AtanValue.hi = q11EdgeS004G003082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P00_exact : edge (q11EdgeS004G003082X - pinnedEdge 0) q11EdgeS004G003082Y = q11EdgeS004G003082P00 := by
  rw [q11EdgeS004G003082P00U_exact]
  exact q11EdgeS004G003082P00AtU_exact

end Li2Lean.P0.Q11Data
end
