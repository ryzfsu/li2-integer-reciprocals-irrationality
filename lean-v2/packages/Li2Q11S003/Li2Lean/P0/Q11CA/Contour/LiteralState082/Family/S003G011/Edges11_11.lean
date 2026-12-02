/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082F02U : Rat := ((96376858408107494861 : Rat) / 19764773452254445000)
def q11EdgeS003G011082F02LogArgument : Rat := ((9312417202553266246907646462721141409321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082F02AtanArgument : Rat := ((96376858408107494861 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082F02U_exact : q11EdgeS003G011082X + frequencyEdge 2 = q11EdgeS003G011082F02U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 2 + (5 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (96376858408107494861 : Int) * 19764773452254445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G011082X + frequencyEdge 2) = N3.frac (96376858408107494861) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082F02U = N3.frac (96376858408107494861) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (96376858408107494861 : Int) * 19764773452254445000 = (96376858408107494861 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X + frequencyEdge 2) = q11EdgeS003G011082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082F02LogArgument_exact : q11EdgeS003G011082F02U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082F02LogArgument := by
  have hBridge1 : q11EdgeS003G011082F02U = N3.frac (96376858408107494861) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96376858408107494861 : Int) * (96376858408107494861 : Int) * (390646269618942091866053022258025000000 : Int) = (9288498836616400328460380837721141409321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082F02U * q11EdgeS003G011082F02U) = N3.frac (9288498836616400328460380837721141409321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02U ^ 2) = (q11EdgeS003G011082F02U * q11EdgeS003G011082F02U) := pow_two q11EdgeS003G011082F02U
  have hBridge8 : (q11EdgeS003G011082F02U ^ 2) = N3.frac (9288498836616400328460380837721141409321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9288498836616400328460380837721141409321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (9312417202553266246907646462721141409321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082F02U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (9312417202553266246907646462721141409321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082F02LogArgument = N3.frac (9312417202553266246907646462721141409321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9312417202553266246907646462721141409321 : Int) * 390646269618942091866053022258025000000 = (9312417202553266246907646462721141409321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082F02U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082F02AtanArgument_exact : q11EdgeS003G011082F02U / q11EdgeS003G011082Y = q11EdgeS003G011082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G011082F02U = N3.frac (96376858408107494861) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96376858408107494861 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (96376858408107494861 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082F02U / q11EdgeS003G011082Y) = N3.frac (96376858408107494861) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082F02AtanArgument = N3.frac (96376858408107494861) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96376858408107494861 : Int) * 4890640646875000000 = (96376858408107494861 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082F02U / q11EdgeS003G011082Y) = q11EdgeS003G011082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082F02LogK : Int := 5
def q11EdgeS003G011082F02LogDown : Rat := ((819084280429 : Rat) / 1099511627776)
def q11EdgeS003G011082F02LogUp : Rat := ((409542140215 : Rat) / 549755813888)
def q11EdgeS003G011082F02LogY : Rat := ((-280427347347 : Rat) / 1918595908205)
theorem q11EdgeS003G011082F02LogK_exact : logRed q11EdgeS003G011082F02LogArgument = q11EdgeS003G011082F02LogK := by
  have hBridge1 : q11EdgeS003G011082F02LogArgument = N3.frac (9312417202553266246907646462721141409321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-39538203858292246224745944711736554919 : Int) * 9312417202553266246907646462721141409321 + (942531078377319611479677270953235413559 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082F02LogArgument.num = (9312417202553266246907646462721141409321 : Int) ∧ q11EdgeS003G011082F02LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (-39538203858292246224745944711736554919) (942531078377319611479677270953235413559) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9312417202553266246907646462721141409321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9312417202553266246907646462721141409321 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9312417202553266246907646462721141409321 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250340313903073469856848356128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9312417202553266246907646462721141409321 : Int) * 1 * (6250340313903073469856848356128400000000 : Int) = (9312417202553266246907646462721141409321 : Int) * 390646269618942091866053022258025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082F02LogArgument / pow2z (4 : Int)) = N3.frac (9312417202553266246907646462721141409321) (6250340313903073469856848356128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6250340313903073469856848356128400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250340313903073469856848356128399999999 rfl
  have hInt41 : (4 : Int) * 6250340313903073469856848356128400000000 < (9312417202553266246907646462721141409321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2935890352047504861295545963649824227962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 128 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G011082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9312417202553266246907646462721141409321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G011082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G011082F02LogDown_exact : rdn (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK) = q11EdgeS003G011082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogArgument = N3.frac (9312417202553266246907646462721141409321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500680627806146939713696712256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9312417202553266246907646462721141409321 : Int) * 1 * (12500680627806146939713696712256800000000 : Int) = (9312417202553266246907646462721141409321 : Int) * 390646269618942091866053022258025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK) = N3.frac (9312417202553266246907646462721141409321) (12500680627806146939713696712256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500680627806146939713696712256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819084280429 : Int) * 12500680627806146939713696712256800000000 ≤ (9312417202553266246907646462721141409321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9228239464510973733246600669044208900096 rfl
  have hInt18 : (9312417202553266246907646462721141409321 : Int) * 1099511627776 < ((819084280429 : Int)+1) * 12500680627806146939713696712256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3272441163295173206467096043212591099903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK)) = N3.frac (819084280429) 1099511627776 := root129_rdn_cert (819084280429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F02LogDown = N3.frac (819084280429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819084280429 : Int) * 1099511627776 = (819084280429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK)) = q11EdgeS003G011082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F02LogUp_exact : rup (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK) = q11EdgeS003G011082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogArgument = N3.frac (9312417202553266246907646462721141409321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500680627806146939713696712256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9312417202553266246907646462721141409321 : Int) * 1 * (12500680627806146939713696712256800000000 : Int) = (9312417202553266246907646462721141409321 : Int) * 390646269618942091866053022258025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK) = N3.frac (9312417202553266246907646462721141409321) (12500680627806146939713696712256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500680627806146939713696712256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819084280430 : Int)-1) * 12500680627806146939713696712256800000000 < (9312417202553266246907646462721141409321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9228239464510973733246600669044208900095 rfl
  have hInt18 : (9312417202553266246907646462721141409321 : Int) * 1099511627776 ≤ (819084280430 : Int) * 12500680627806146939713696712256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3272441163295173206467096043212591099904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK)) = N3.frac (819084280430) 1099511627776 := root129_rup_cert (819084280430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F02LogUp = N3.frac (409542140215) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819084280430 : Int) * 549755813888 = (409542140215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082F02LogArgument / pow2z q11EdgeS003G011082F02LogK)) = q11EdgeS003G011082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F02LogY_exact : logCoordinate q11EdgeS003G011082F02LogDown = q11EdgeS003G011082F02LogY := by
  have hBridge1 : q11EdgeS003G011082F02LogDown = N3.frac (819084280429) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819084280429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280427347347 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082F02LogDown - (1 : Rat)) = N3.frac (-280427347347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819084280429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918595908205 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082F02LogDown + (1 : Rat)) = N3.frac (1918595908205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280427347347 : Int) * 1099511627776 * (1918595908205 : Int) = (-280427347347 : Int) * 1099511627776 * (1918595908205 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082F02LogDown - (1 : Rat)) / (q11EdgeS003G011082F02LogDown + (1 : Rat))) = N3.frac (-280427347347) (1918595908205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082F02LogDown = ((q11EdgeS003G011082F02LogDown - (1 : Rat)) / (q11EdgeS003G011082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082F02LogDown = N3.frac (-280427347347) (1918595908205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt23 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280427347347 : Int) * 1918595908205 = (-280427347347 : Int) * 1918595908205 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082F02LogDown = q11EdgeS003G011082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082F02LogH0 : Rat := ((7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524 : Rat) / 7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875)
def q11EdgeS003G011082F02LogH1 : Rat := ((2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083 : Rat) / 6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625)
def q11EdgeS003G011082F02LogH2 : Rat := ((111432340334928332789876443823357568384819141239911368558058357510198959904 : Rat) / 548647959886212253017320791664275409658993025835223505832795109285191421875)
def q11EdgeS003G011082F02LogH3 : Rat := ((151568091573249466561509270742100508413033086841767 : Rat) / 1043337412557681694947391435415031519189979007748125)
def q11EdgeS003G011082F02LogH4 : Rat := ((41198868323051331540987956 : Rat) / 364420015639115909845880475)
def q11EdgeS003G011082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F02LogP1 : Rat := ((78639497140074987938409 : Rat) / 3681010258980968786322025)
def q11EdgeS003G011082F02LogP2 : Rat := ((6184170510443862207136103726491426831977451281 : Rat) / 13549836526723138895420667992403006742727000100625)
def q11EdgeS003G011082F02LogP3 : Rat := ((486320059169786180365981635020606707534332415053631691448336426151929 : Rat) / 49877087262382932092483708333115946332635729621383955075708646298653765625)
def q11EdgeS003G011082F02LogP4 : Rat := ((38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961 : Rat) / 183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625)
def q11EdgeS003G011082F02LogP5 : Rat := ((3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049 : Rat) / 675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625)
def q11EdgeS003G011082F02LogP6 : Rat := ((236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041 : Rat) / 2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625)
theorem q11EdgeS003G011082F02LogH6_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 6 0 = q11EdgeS003G011082F02LogH6 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082F02LogH5_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 5 1 = q11EdgeS003G011082F02LogH5 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78639497140074987938409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681010258980968786322025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH6)) = q11EdgeS003G011082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 5 0 q11EdgeS003G011082F02LogH6 q11EdgeS003G011082F02LogH5 q11EdgeS003G011082F02LogH6_exact hBridge32
theorem q11EdgeS003G011082F02LogH4_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 4 2 = q11EdgeS003G011082F02LogH4 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH4 = N3.frac (41198868323051331540987956) (364420015639115909845880475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40491112848790656649542275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78639497140074987938409 : Int) * (1 : Int) * (40491112848790656649542275 : Int) = (78639497140074987938409 : Int) * 3681010258980968786322025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH5) = N3.frac (78639497140074987938409) (40491112848790656649542275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40491112848790656649542275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364420015639115909845880475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40491112848790656649542275 + (78639497140074987938409 : Int) * 9) * (364420015639115909845880475 : Int) = (41198868323051331540987956 : Int) * 9 * 40491112848790656649542275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH5)) = N3.frac (41198868323051331540987956) (364420015639115909845880475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364420015639115909845880475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364420015639115909845880475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41198868323051331540987956 : Int) * 364420015639115909845880475 = (41198868323051331540987956 : Int) * 364420015639115909845880475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH5)) = q11EdgeS003G011082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 4 1 q11EdgeS003G011082F02LogH5 q11EdgeS003G011082F02LogH4 q11EdgeS003G011082F02LogH5_exact hBridge32
theorem q11EdgeS003G011082F02LogH3_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 3 3 = q11EdgeS003G011082F02LogH3 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH3 = N3.frac (151568091573249466561509270742100508413033086841767) (1043337412557681694947391435415031519189979007748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F02LogH4 = N3.frac (41198868323051331540987956) (364420015639115909845880475) := rfl
  have hInt19 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364420015639115909845880475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149048201793954527849627347916433074169997001106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78639497140074987938409 : Int) * (41198868323051331540987956 : Int) * (149048201793954527849627347916433074169997001106875 : Int) = (359984254184991244554560403666776320433726533556 : Int) * 3681010258980968786322025 * 364420015639115909845880475 := rfl
  have hBridge23 : ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH4) = N3.frac (359984254184991244554560403666776320433726533556) (149048201793954527849627347916433074169997001106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149048201793954527849627347916433074169997001106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1043337412557681694947391435415031519189979007748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149048201793954527849627347916433074169997001106875 + (359984254184991244554560403666776320433726533556 : Int) * 7) * (1043337412557681694947391435415031519189979007748125 : Int) = (151568091573249466561509270742100508413033086841767 : Int) * 7 * 149048201793954527849627347916433074169997001106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH4)) = N3.frac (151568091573249466561509270742100508413033086841767) (1043337412557681694947391435415031519189979007748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1043337412557681694947391435415031519189979007748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1043337412557681694947391435415031519189979007748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151568091573249466561509270742100508413033086841767 : Int) * 1043337412557681694947391435415031519189979007748125 = (151568091573249466561509270742100508413033086841767 : Int) * 1043337412557681694947391435415031519189979007748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH4)) = q11EdgeS003G011082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 3 2 q11EdgeS003G011082F02LogH4 q11EdgeS003G011082F02LogH3 q11EdgeS003G011082F02LogH4_exact hBridge32
theorem q11EdgeS003G011082F02LogH2_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 2 4 = q11EdgeS003G011082F02LogH2 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH2 = N3.frac (111432340334928332789876443823357568384819141239911368558058357510198959904) (548647959886212253017320791664275409658993025835223505832795109285191421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F02LogH3 = N3.frac (151568091573249466561509270742100508413033086841767) (1043337412557681694947391435415031519189979007748125) := rfl
  have hInt19 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1043337412557681694947391435415031519189979007748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78639497140074987938409 : Int) * (151568091573249466561509270742100508413033086841767 : Int) * (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) = (1702748357685882186412285490502486453020536072866667391499335653160675529 : Int) * 3681010258980968786322025 * 1043337412557681694947391435415031519189979007748125 := rfl
  have hBridge23 : ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH3) = N3.frac (1702748357685882186412285490502486453020536072866667391499335653160675529) (548647959886212253017320791664275409658993025835223505832795109285191421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 548647959886212253017320791664275409658993025835223505832795109285191421875 + (1702748357685882186412285490502486453020536072866667391499335653160675529 : Int) * 5) * (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) = (111432340334928332789876443823357568384819141239911368558058357510198959904 : Int) * 5 * 548647959886212253017320791664275409658993025835223505832795109285191421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH3)) = N3.frac (111432340334928332789876443823357568384819141239911368558058357510198959904) (548647959886212253017320791664275409658993025835223505832795109285191421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111432340334928332789876443823357568384819141239911368558058357510198959904 : Int) * 548647959886212253017320791664275409658993025835223505832795109285191421875 = (111432340334928332789876443823357568384819141239911368558058357510198959904 : Int) * 548647959886212253017320791664275409658993025835223505832795109285191421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH3)) = q11EdgeS003G011082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 2 3 q11EdgeS003G011082F02LogH3 q11EdgeS003G011082F02LogH2 q11EdgeS003G011082F02LogH3_exact hBridge32
theorem q11EdgeS003G011082F02LogH1_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 1 5 = q11EdgeS003G011082F02LogH1 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH1 = N3.frac (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083) (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F02LogH2 = N3.frac (111432340334928332789876443823357568384819141239911368558058357510198959904) (548647959886212253017320791664275409658993025835223505832795109285191421875) := rfl
  have hInt19 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (548647959886212253017320791664275409658993025835223505832795109285191421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2019578768910126339449681977055962189841271506168440094024724697791069458223517995711896361379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78639497140074987938409 : Int) * (111432340334928332789876443823357568384819141239911368558058357510198959904 : Int) * (2019578768910126339449681977055962189841271506168440094024724697791069458223517995711896361379296875 : Int) = (8762983209080459350008263157250974474103485162766890944948818874974439207455185176754617012552736 : Int) * 3681010258980968786322025 * 548647959886212253017320791664275409658993025835223505832795109285191421875 := rfl
  have hBridge23 : ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH2) = N3.frac (8762983209080459350008263157250974474103485162766890944948818874974439207455185176754617012552736) (2019578768910126339449681977055962189841271506168440094024724697791069458223517995711896361379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2019578768910126339449681977055962189841271506168440094024724697791069458223517995711896361379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2019578768910126339449681977055962189841271506168440094024724697791069458223517995711896361379296875 + (8762983209080459350008263157250974474103485162766890944948818874974439207455185176754617012552736 : Int) * 3) * (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 : Int) = (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083 : Int) * 3 * 2019578768910126339449681977055962189841271506168440094024724697791069458223517995711896361379296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH2)) = N3.frac (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083) (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083 : Int) * 6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 = (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083 : Int) * 6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH2)) = q11EdgeS003G011082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 1 4 q11EdgeS003G011082F02LogH2 q11EdgeS003G011082F02LogH1 q11EdgeS003G011082F02LogH2_exact hBridge32
theorem q11EdgeS003G011082F02LogH0_exact : hsum (q11EdgeS003G011082F02LogY ^ 2) 0 6 = q11EdgeS003G011082F02LogH0 := by
  have hBridge1 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt2 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge6 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge8 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F02LogH0 = N3.frac (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524) (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F02LogH1 = N3.frac (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083) (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625) := rfl
  have hInt19 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78639497140074987938409 : Int) * (2045867718537367717499706766527715113263581961656740766859571154415992775845883551242160212416955083 : Int) * (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) = (53628669533630356335305719898386584434236723527855254380099363885182635738824173367773540510133888347513265201597107827649 : Int) * 3681010258980968786322025 * 6058736306730379018349045931167886569523814518505320282074174093373208374670553987135689084137890625 := rfl
  have hBridge23 : ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH1) = N3.frac (53628669533630356335305719898386584434236723527855254380099363885182635738824173367773540510133888347513265201597107827649) (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 + (53628669533630356335305719898386584434236723527855254380099363885182635738824173367773540510133888347513265201597107827649 : Int) * 1) * (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) = (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524 : Int) * 1 * 7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH1)) = N3.frac (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524) (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524 : Int) * 7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 = (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524 : Int) * 7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F02LogY ^ 2) * q11EdgeS003G011082F02LogH1)) = q11EdgeS003G011082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 0 5 q11EdgeS003G011082F02LogH1 q11EdgeS003G011082F02LogH0 q11EdgeS003G011082F02LogH1_exact hBridge32
theorem q11EdgeS003G011082F02LogP0_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F02LogP0 := by
  have hBridge1 : q11EdgeS003G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082F02LogP1_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F02LogP1 := by
  have hBridge1 : q11EdgeS003G011082F02LogP1 = N3.frac (78639497140074987938409) (3681010258980968786322025) := rfl
  have hBridge2 : q11EdgeS003G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt4 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge8 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge10 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78639497140074987938409 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1 * 3681010258980968786322025 := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogP0 * (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78639497140074987938409 : Int) * 3681010258980968786322025 = (78639497140074987938409 : Int) * 3681010258980968786322025 := rfl
  have hBridge19 : (q11EdgeS003G011082F02LogP0 * (q11EdgeS003G011082F02LogY ^ 2)) = q11EdgeS003G011082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 0 q11EdgeS003G011082F02LogP0 q11EdgeS003G011082F02LogP1 q11EdgeS003G011082F02LogP0_exact hBridge19
theorem q11EdgeS003G011082F02LogP2_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F02LogP2 := by
  have hBridge1 : q11EdgeS003G011082F02LogP2 = N3.frac (6184170510443862207136103726491426831977451281) (13549836526723138895420667992403006742727000100625) := rfl
  have hBridge2 : q11EdgeS003G011082F02LogP1 = N3.frac (78639497140074987938409) (3681010258980968786322025) := rfl
  have hBridge3 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt4 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge8 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge10 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge9.trans hBridge8
  have hInt11 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13549836526723138895420667992403006742727000100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78639497140074987938409 : Int) * (78639497140074987938409 : Int) * (13549836526723138895420667992403006742727000100625 : Int) = (6184170510443862207136103726491426831977451281 : Int) * 3681010258980968786322025 * 3681010258980968786322025 := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogP1 * (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (6184170510443862207136103726491426831977451281) (13549836526723138895420667992403006742727000100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13549836526723138895420667992403006742727000100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13549836526723138895420667992403006742727000100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6184170510443862207136103726491426831977451281 : Int) * 13549836526723138895420667992403006742727000100625 = (6184170510443862207136103726491426831977451281 : Int) * 13549836526723138895420667992403006742727000100625 := rfl
  have hBridge19 : (q11EdgeS003G011082F02LogP1 * (q11EdgeS003G011082F02LogY ^ 2)) = q11EdgeS003G011082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 1 q11EdgeS003G011082F02LogP1 q11EdgeS003G011082F02LogP2 q11EdgeS003G011082F02LogP1_exact hBridge19
theorem q11EdgeS003G011082F02LogP3_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F02LogP3 := by
  have hBridge1 : q11EdgeS003G011082F02LogP3 = N3.frac (486320059169786180365981635020606707534332415053631691448336426151929) (49877087262382932092483708333115946332635729621383955075708646298653765625) := rfl
  have hBridge2 : q11EdgeS003G011082F02LogP2 = N3.frac (6184170510443862207136103726491426831977451281) (13549836526723138895420667992403006742727000100625) := rfl
  have hBridge3 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt4 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge8 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge10 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge9.trans hBridge8
  have hInt11 : (13549836526723138895420667992403006742727000100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49877087262382932092483708333115946332635729621383955075708646298653765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6184170510443862207136103726491426831977451281 : Int) * (78639497140074987938409 : Int) * (49877087262382932092483708333115946332635729621383955075708646298653765625 : Int) = (486320059169786180365981635020606707534332415053631691448336426151929 : Int) * 13549836526723138895420667992403006742727000100625 * 3681010258980968786322025 := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogP2 * (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (486320059169786180365981635020606707534332415053631691448336426151929) (49877087262382932092483708333115946332635729621383955075708646298653765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49877087262382932092483708333115946332635729621383955075708646298653765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49877087262382932092483708333115946332635729621383955075708646298653765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486320059169786180365981635020606707534332415053631691448336426151929 : Int) * 49877087262382932092483708333115946332635729621383955075708646298653765625 = (486320059169786180365981635020606707534332415053631691448336426151929 : Int) * 49877087262382932092483708333115946332635729621383955075708646298653765625 := rfl
  have hBridge19 : (q11EdgeS003G011082F02LogP2 * (q11EdgeS003G011082F02LogY ^ 2)) = q11EdgeS003G011082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 2 q11EdgeS003G011082F02LogP2 q11EdgeS003G011082F02LogP3 q11EdgeS003G011082F02LogP2_exact hBridge19
theorem q11EdgeS003G011082F02LogP4_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F02LogP4 := by
  have hBridge1 : q11EdgeS003G011082F02LogP4 = N3.frac (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961) (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625) := rfl
  have hBridge2 : q11EdgeS003G011082F02LogP3 = N3.frac (486320059169786180365981635020606707534332415053631691448336426151929) (49877087262382932092483708333115946332635729621383955075708646298653765625) := rfl
  have hBridge3 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt4 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge8 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge10 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge9.trans hBridge8
  have hInt11 : (49877087262382932092483708333115946332635729621383955075708646298653765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486320059169786180365981635020606707534332415053631691448336426151929 : Int) * (78639497140074987938409 : Int) * (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 : Int) = (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961 : Int) * 49877087262382932092483708333115946332635729621383955075708646298653765625 * 3681010258980968786322025 := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogP3 * (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961) (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961 : Int) * 183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 = (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961 : Int) * 183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 := rfl
  have hBridge19 : (q11EdgeS003G011082F02LogP3 * (q11EdgeS003G011082F02LogY ^ 2)) = q11EdgeS003G011082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 3 q11EdgeS003G011082F02LogP3 q11EdgeS003G011082F02LogP4 q11EdgeS003G011082F02LogP3_exact hBridge19
theorem q11EdgeS003G011082F02LogP5_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F02LogP5 := by
  have hBridge1 : q11EdgeS003G011082F02LogP5 = N3.frac (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049) (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625) := rfl
  have hBridge2 : q11EdgeS003G011082F02LogP4 = N3.frac (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961) (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625) := rfl
  have hBridge3 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt4 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge8 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge10 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge9.trans hBridge8
  have hInt11 : (183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38243964902243499243946222102262508614136700778649759141657788799842540144912852028728540961 : Int) * (78639497140074987938409 : Int) * (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 : Int) = (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049 : Int) * 183598069900920576313607452459632926349206500560767281274974972526460859838501635973808760125390625 * 3681010258980968786322025 := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogP4 * (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049) (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049 : Int) * 675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 = (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049 : Int) * 675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 := rfl
  have hBridge19 : (q11EdgeS003G011082F02LogP4 * (q11EdgeS003G011082F02LogY ^ 2)) = q11EdgeS003G011082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 4 q11EdgeS003G011082F02LogP4 q11EdgeS003G011082F02LogP5 q11EdgeS003G011082F02LogP4_exact hBridge19
theorem q11EdgeS003G011082F02LogP6_exact : (q11EdgeS003G011082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F02LogP6 := by
  have hBridge1 : q11EdgeS003G011082F02LogP6 = N3.frac (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041) (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625) := rfl
  have hBridge2 : q11EdgeS003G011082F02LogP5 = N3.frac (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049) (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625) := rfl
  have hBridge3 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hInt4 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge8 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge10 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge9.trans hBridge8
  have hInt11 : (675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007486168555105874462506488551903011059741139947170221946782387664638787148887135091726129621535178068163901671049 : Int) * (78639497140074987938409 : Int) * (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 : Int) = (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041 : Int) * 675826378834393660855433223977779939313255884369188920749961615047084416233264223449496529641558853422866665161410166015625 * 3681010258980968786322025 := rfl
  have hBridge15 : (q11EdgeS003G011082F02LogP5 * (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041) (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041 : Int) * 2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 = (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041 : Int) * 2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 := rfl
  have hBridge19 : (q11EdgeS003G011082F02LogP5 * (q11EdgeS003G011082F02LogY ^ 2)) = q11EdgeS003G011082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02LogY ^ 2) 5 q11EdgeS003G011082F02LogP5 q11EdgeS003G011082F02LogP6 q11EdgeS003G011082F02LogP5_exact hBridge19
def q11EdgeS003G011082F02LogPositive : QI := ⟨((1743441438529 : Rat) / 549755813888), ((3486882877123 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G011082F02LogPositive_exact : logPos q11EdgeS003G011082F02LogArgument q11EdgeS003G011082F02LogK = q11EdgeS003G011082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082F02LogArgument q11EdgeS003G011082F02LogK q11EdgeS003G011082F02LogDown q11EdgeS003G011082F02LogUp q11EdgeS003G011082F02LogY q11EdgeS003G011082F02LogH0 q11EdgeS003G011082F02LogP6 q11EdgeS003G011082F02LogPositive
    q11EdgeS003G011082F02LogDown_exact q11EdgeS003G011082F02LogUp_exact q11EdgeS003G011082F02LogY_exact q11EdgeS003G011082F02LogH0_exact q11EdgeS003G011082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02LogDown = N3.frac (819084280429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F02LogUp = N3.frac (409542140215) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G011082F02LogY = N3.frac (-280427347347) (1918595908205) := rfl
  have hBridge7 : q11EdgeS003G011082F02LogH0 = N3.frac (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524) (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875) := rfl
  have hBridge8 : q11EdgeS003G011082F02LogP6 = N3.frac (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041) (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819084280429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819084280428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918595908205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918595908204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280427347347 : Int) * 1 < (0 : Int) * 1918595908205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280427347346 rfl
  have hBridge16 : q11EdgeS003G011082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082F02LogY) = N3.frac (280427347347) (1918595908205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280427347347) (1918595908205))
  have hInt18 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280427347347 : Int) * (7487718836711960625745071183653965916880051451588933382629677129403111214304730631312235366567281275999046581977108933999524 : Int) * (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) = (-2099761131059299757785200547491771128827021518949961376751936124637588135276303651852266821551380857430034010284927837037541414680662828 : Int) * 1918595908205 * 7434090167178330269409765463755579332445814728061078128249577765517928578565906457944461826057147387651533316775511826171875 := rfl
  have hBridge22 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0) = N3.frac (-2099761131059299757785200547491771128827021518949961376751936124637588135276303651852266821551380857430034010284927837037541414680662828) (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2099761131059299757785200547491771128827021518949961376751936124637588135276303651852266821551380857430034010284927837037541414680662828 : Int) * (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) = (-4199522262118599515570401094983542257654043037899922753503872249275176270552607303704533643102761714860068020569855674075082829361325656 : Int) * 1 * 14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) = N3.frac (-4199522262118599515570401094983542257654043037899922753503872249275176270552607303704533643102761714860068020569855674075082829361325656) (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4772936768233138978695489513719293979412864801619205642572853730457371783216586612994017818338505792306200113670873112438241913343333065251466093181300048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280427347347 : Int) * (236507199950904331534765007715545488102333194710608921934299000657072917358889900508946543817235135739674321500924701378562085754590421041 : Int) * (4772936768233138978695489513719293979412864801619205642572853730457371783216586612994017818338505792306200113670873112438241913343333065251466093181300048828125 : Int) = (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * 1918595908205 * 2487723833779361731428606986675815190545232147736569159974908615651293006410431449059402127777981457110307729773006493785754275734259221992431640625 := rfl
  have hBridge32 : ((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) = N3.frac (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227) (4772936768233138978695489513719293979412864801619205642572853730457371783216586612994017818338505792306200113670873112438241913343333065251466093181300048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918595908205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280427347347 : Int) * (-280427347347 : Int) * (3681010258980968786322025 : Int) = (78639497140074987938409 : Int) * 1918595908205 * 1918595908205 := rfl
  have hBridge37 : (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) = N3.frac (78639497140074987938409) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082F02LogY ^ 2) = (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogY) := pow_two q11EdgeS003G011082F02LogY
  have hBridge39 : (q11EdgeS003G011082F02LogY ^ 2) = N3.frac (78639497140074987938409) (3681010258980968786322025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681010258980968786322025 - (78639497140074987938409 : Int) * 1) * (3681010258980968786322025 : Int) = (3602370761840893798383616 : Int) * 1 * 3681010258980968786322025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2)) = N3.frac (3602370761840893798383616) (3681010258980968786322025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4772936768233138978695489513719293979412864801619205642572853730457371783216586612994017818338505792306200113670873112438241913343333065251466093181300048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681010258980968786322025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4670969829559315184048264842649367237343000619718009644031749302391287335393077715770809780899896795364555217893007643742598742565108428976870863667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3602370761840893798383616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * 3681010258980968786322025 * (4670969829559315184048264842649367237343000619718009644031749302391287335393077715770809780899896795364555217893007643742598742565108428976870863667200000000000 : Int) = (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * 4772936768233138978695489513719293979412864801619205642572853730457371783216586612994017818338505792306200113670873112438241913343333065251466093181300048828125 * (3602370761840893798383616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))) = N3.frac (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227) (4670969829559315184048264842649367237343000619718009644031749302391287335393077715770809780899896795364555217893007643742598742565108428976870863667200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4670969829559315184048264842649367237343000619718009644031749302391287335393077715770809780899896795364555217893007643742598742565108428976870863667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * (2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 : Int) = (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * 1 * 4670969829559315184048264842649367237343000619718009644031749302391287335393077715770809780899896795364555217893007643742598742565108428976870863667200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2)))) = N3.frac (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227) (2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G011082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G011082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409542140215 : Int) * 1099511627776 - (819084280429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G011082F02LogUp - q11EdgeS003G011082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819084280429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819084280429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819084280429 : Int) = (1 : Int) * 1099511627776 * (819084280429 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082F02LogUp - q11EdgeS003G011082F02LogDown) / q11EdgeS003G011082F02LogDown) = N3.frac (1) (819084280429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5138066812515246702453091326914303961077300681689810608434924232630416068932385487347890758989886474901010739682308408116858616821619271874557950033920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4199522262118599515570401094983542257654043037899922753503872249275176270552607303704533643102761714860068020569855674075082829361325656 : Int) * 2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 - (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * 14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375) * (5138066812515246702453091326914303961077300681689810608434924232630416068932385487347890758989886474901010739682308408116858616821619271874557950033920000000000 : Int) = (-1512823621221508094318441161397840042343268268655204216512157950173293535591243634224983948141690962787750538379751089657343197454208629393452346507859244607309 : Int) * 14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 * 2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) = N3.frac (-1512823621221508094318441161397840042343268268655204216512157950173293535591243634224983948141690962787750538379751089657343197454208629393452346507859244607309) (5138066812515246702453091326914303961077300681689810608434924232630416068932385487347890758989886474901010739682308408116858616821619271874557950033920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5138066812515246702453091326914303961077300681689810608434924232630416068932385487347890758989886474901010739682308408116858616821619271874557950033920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1512823621221508094318441161397840042343268268655204216512157950173293535591243634224983948141690962787750538379751089657343197454208629393452346507859244607309 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5138066812515246702453091326914303961077300681689810608434924232630416068932385487347890758989886474901010739682308408116858616821619271874557950033920000000000) * (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 : Int) = (159124599627893884330324211234801027333598442730612640113880194476709026017485815327485974681567201943610020617514932330198791166092741598878756435341323260057556642843 : Int) * 5138066812515246702453091326914303961077300681689810608434924232630416068932385487347890758989886474901010739682308408116858616821619271874557950033920000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogK : Rat) * L2.lo)) = N3.frac (159124599627893884330324211234801027333598442730612640113880194476709026017485815327485974681567201943610020617514932330198791166092741598878756435341323260057556642843) (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4199522262118599515570401094983542257654043037899922753503872249275176270552607303704533643102761714860068020569855674075082829361325656 : Int) * 2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 + (66323086710698630326066392424668409563651646674240111297146872970215968228508043988352624524090952695242344724196361615178279761307328600983484328227 : Int) * 14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375) * (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 : Int) = (-7564118104648432563956835939815739578373636332875684855727507302329236472611466870097742772964697074408751732603423864354396031737120992218500503317659567815551 : Int) * 14263014975975368845433671299230178739469805532135509290180460119941644713403979997129029374614065426442836765959729074237946604052734375 * 2335484914779657592024132421324683618671500309859004822015874651195643667696538857885404890449948397682277608946503821871299371282554214488435431833600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) = N3.frac (-7564118104648432563956835939815739578373636332875684855727507302329236472611466870097742772964697074408751732603423864354396031737120992218500503317659567815551) (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819084280429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7564118104648432563956835939815739578373636332875684855727507302329236472611466870097742772964697074408751732603423864354396031737120992218500503317659567815551 : Int) * 819084280429 + (1 : Int) * 25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000) * (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 : Int) = (-7564118104617067862330379653150690031023923719672609108327826334935122296532935490143811822859656508619982071865797610262485149214562355783760916655259567815551 : Int) * 25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 * 819084280429 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogUp - q11EdgeS003G011082F02LogDown) / q11EdgeS003G011082F02LogDown)) = N3.frac (-7564118104617067862330379653150690031023923719672609108327826334935122296532935490143811822859656508619982071865797610262485149214562355783760916655259567815551) (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7564118104617067862330379653150690031023923719672609108327826334935122296532935490143811822859656508619982071865797610262485149214562355783760916655259567815551 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000) * (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 : Int) = (159124599630804963645539597610096713560656538251660041624153428720798070249193150848573608118231475268810153213233106158122142936695355859399112453514325480795560448997 : Int) * 25690334062576233512265456634571519805386503408449053042174621163152080344661927436739453794949432374505053698411542040584293084108096359372789750169600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogUp - q11EdgeS003G011082F02LogDown) / q11EdgeS003G011082F02LogDown)) + ((q11EdgeS003G011082F02LogK : Rat) * L2.hi)) = N3.frac (159124599630804963645539597610096713560656538251660041624153428720798070249193150848573608118231475268810153213233106158122142936695355859399112453514325480795560448997) (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3486882877058 : Int) * 50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 ≤ (159124599627893884330324211234801027333598442730612640113880194476709026017485815327485974681567201943610020617514932330198791166092741598878756435341323260057556642843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21149364197788326144510272429159831072357694767875597168667887495891197812888560797820542771524557709503874029611462948254236440463492284266031337295067821628790407168 rfl
  have hInt115 : (159124599627893884330324211234801027333598442730612640113880194476709026017485815327485974681567201943610020617514932330198791166092741598878756435341323260057556642843 : Int) * 1099511627776 < ((3486882877058 : Int)+1) * 50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29027069518180879934133197560237668547537819701751459554329419463390209110279266227061202921736052396951308975098580099761960989435133417633948643504932178371209592831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogK : Rat) * L2.lo))) = N3.frac (3486882877058) 1099511627776 := root129_rdn_cert (3486882877058 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3486882877123 : Int)-1) * 50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 < (159124599630804963645539597610096713560656538251660041624153428720798070249193150848573608118231475268810153213233106158122142936695355859399112453514325480795560448997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10623162833272014653460589931310397464368071727308537139330171594476945160996645095728981817819502185497595014294134932349750952718625687102821866600496750896896540671 rfl
  have hInt119 : (159124599630804963645539597610096713560656538251660041624153428720798070249193150848573608118231475268810153213233106158122142936695355859399112453514325480795560448997 : Int) * 1099511627776 ≤ (3486882877123 : Int) * 50176433715969206078643469989397499619895514469627056722997306959281406923167827024881745693260610106455183004710043048016197429898625701899979980800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39553270882697191425182880058087102155527442742318519583667135364804461762171181929152763875441107920957587990415908115666446477180000014797158114199503249103103459328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogUp - q11EdgeS003G011082F02LogDown) / q11EdgeS003G011082F02LogDown)) + ((q11EdgeS003G011082F02LogK : Rat) * L2.hi))) = N3.frac (3486882877123) 1099511627776 := root129_rup_cert (3486882877123 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082F02LogPositive.lo = N3.frac (1743441438529) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G011082F02LogPositive.hi = N3.frac (3486882877123) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3486882877058 : Int) * 549755813888 = (1743441438529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogK : Rat) * L2.lo))) = q11EdgeS003G011082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3486882877123 : Int) * 1099511627776 = (3486882877123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082F02LogY * q11EdgeS003G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F02LogY) * q11EdgeS003G011082F02LogP6) / ((1 : Rat) - (q11EdgeS003G011082F02LogY ^ 2))))) + ((q11EdgeS003G011082F02LogUp - q11EdgeS003G011082F02LogDown) / q11EdgeS003G011082F02LogDown)) + ((q11EdgeS003G011082F02LogK : Rat) * L2.hi))) = q11EdgeS003G011082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082F02LogValue : QI := ⟨((1743441438529 : Rat) / 549755813888), ((3486882877123 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G011082F02LogValue_exact : logI q11EdgeS003G011082F02LogArgument = q11EdgeS003G011082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082F02LogArgument q11EdgeS003G011082F02LogK q11EdgeS003G011082F02LogPositive q11EdgeS003G011082F02LogValue q11EdgeS003G011082F02LogK_exact q11EdgeS003G011082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02LogArgument = N3.frac (9312417202553266246907646462721141409321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (9312417202553266246907646462721141409321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9312417202553266246907646462721141409320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F02LogPositive.lo = N3.frac (1743441438529) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G011082F02LogPositive.hi = N3.frac (3486882877123) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G011082F02LogValue.lo = N3.frac (1743441438529) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G011082F02LogValue.hi = N3.frac (3486882877123) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1743441438529 : Int) * 549755813888 = (1743441438529 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G011082F02LogPositive.lo = q11EdgeS003G011082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3486882877123 : Int) * 1099511627776 = (3486882877123 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G011082F02LogPositive.hi = q11EdgeS003G011082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082F02AtanMagnitude : Rat := ((96376858408107494861 : Rat) / 4890640646875000000)
def q11EdgeS003G011082F02AtanReduced : Rat := ((4890640646875000000 : Rat) / 96376858408107494861)
def q11EdgeS003G011082F02AtanRatio : Rat := ((4890640646875000000 : Rat) / 96376858408107494861)
def q11EdgeS003G011082F02AtanDown : Rat := ((55794682949 : Rat) / 1099511627776)
def q11EdgeS003G011082F02AtanUp : Rat := ((27897341475 : Rat) / 549755813888)
def q11EdgeS003G011082F02AtanIndex : Nat := 0
theorem q11EdgeS003G011082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082F02AtanArgument = q11EdgeS003G011082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082F02AtanArgument = N3.frac (96376858408107494861) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (96376858408107494861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96376858408107494861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082F02AtanMagnitude = N3.frac (96376858408107494861) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (96376858408107494861 : Int) * 4890640646875000000 = (96376858408107494861 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082F02AtanArgument = q11EdgeS003G011082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082F02AtanMagnitude = q11EdgeS003G011082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G011082F02AtanMagnitude = N3.frac (96376858408107494861) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (96376858408107494861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91486217761232494860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (96376858408107494861 : Int) = (4890640646875000000 : Int) * 1 * (96376858408107494861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082F02AtanMagnitude) = N3.frac (4890640646875000000) (96376858408107494861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082F02AtanReduced = N3.frac (4890640646875000000) (96376858408107494861) := rfl
  have hInt14 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 96376858408107494861 = (4890640646875000000 : Int) * 96376858408107494861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082F02AtanMagnitude) = q11EdgeS003G011082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082F02AtanIndex_exact : atIdx q11EdgeS003G011082F02AtanReduced = q11EdgeS003G011082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G011082F02AtanReduced = N3.frac (4890640646875000000) (96376858408107494861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (96376858408107494861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96376858408107494860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4890640646875000000 : Int) * 8 < (1 : Int) * 96376858408107494861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57251733233107494860 rfl
  have hBridge13 : q11EdgeS003G011082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082F02AtanIndex]
theorem q11EdgeS003G011082F02AtanRatio_exact : (q11EdgeS003G011082F02AtanReduced - (q11EdgeS003G011082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082F02AtanReduced * ((q11EdgeS003G011082F02AtanIndex : Rat) / 4)) = q11EdgeS003G011082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G011082F02AtanReduced = N3.frac (4890640646875000000) (96376858408107494861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 1 - (0 : Int) * 96376858408107494861) * (96376858408107494861 : Int) = (4890640646875000000 : Int) * 96376858408107494861 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082F02AtanReduced - ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4890640646875000000) (96376858408107494861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 96376858408107494861 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082F02AtanReduced * ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082F02AtanReduced * ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4890640646875000000 : Int) * 1 * (96376858408107494861 : Int) = (4890640646875000000 : Int) * 96376858408107494861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F02AtanReduced - ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F02AtanReduced * ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4890640646875000000) (96376858408107494861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082F02AtanRatio = N3.frac (4890640646875000000) (96376858408107494861) := rfl
  have hInt35 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (96376858408107494861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4890640646875000000 : Int) * 96376858408107494861 = (4890640646875000000 : Int) * 96376858408107494861 := rfl
  have hBridge38 : ((q11EdgeS003G011082F02AtanReduced - ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F02AtanReduced * ((q11EdgeS003G011082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082F02AtanDown_exact : rdn q11EdgeS003G011082F02AtanRatio = q11EdgeS003G011082F02AtanDown := by
  have hBridge1 : q11EdgeS003G011082F02AtanRatio = N3.frac (4890640646875000000) (96376858408107494861) := rfl
  have hInt2 : 0 < (96376858408107494861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55794682949 : Int) * 96376858408107494861 ≤ (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11978330719858174911 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 < ((55794682949 : Int)+1) * 96376858408107494861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84398527688249319949 rfl
  have hBridge5 : (rdn q11EdgeS003G011082F02AtanRatio) = N3.frac (55794682949) 1099511627776 := root129_rdn_cert (55794682949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55794682949 : Int) * 1099511627776 = (55794682949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082F02AtanRatio) = q11EdgeS003G011082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082F02AtanUp_exact : rup q11EdgeS003G011082F02AtanRatio = q11EdgeS003G011082F02AtanUp := by
  have hBridge1 : q11EdgeS003G011082F02AtanRatio = N3.frac (4890640646875000000) (96376858408107494861) := rfl
  have hInt2 : 0 < (96376858408107494861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55794682950 : Int)-1) * 96376858408107494861 < (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11978330719858174910 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 ≤ (55794682950 : Int) * 96376858408107494861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84398527688249319950 rfl
  have hBridge5 : (rup q11EdgeS003G011082F02AtanRatio) = N3.frac (55794682950) 1099511627776 := root129_rup_cert (55794682950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F02AtanUp = N3.frac (27897341475) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55794682950 : Int) * 549755813888 = (27897341475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082F02AtanRatio) = q11EdgeS003G011082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082F02AtanH0 : Rat := ((8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G011082F02AtanH1 : Rat := ((2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G011082F02AtanH2 : Rat := ((1222177404189665230077473862422426291778245414867399896920070136140762762093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G011082F02AtanH3 : Rat := ((144399487562523295946281405220046260939296167267535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G011082F02AtanH4 : Rat := ((13270166595952506039738527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G011082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F02AtanP1 : Rat := ((3113046645379431336601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G011082F02AtanP2 : Rat := ((9691059416308130923971185646484821362233201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G011082F02AtanP3 : Rat := ((30168720006110776886498750566808217265780838127391506037688689801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G011082F02AtanP4 : Rat := ((93916632610414491240318422210408887316350659661349439542734200384943348696933906706401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G011082F02AtanP5 : Rat := ((292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G011082F02AtanP6 : Rat := ((910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G011082F02AtanH6_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 6 0 = q11EdgeS003G011082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082F02AtanH5_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 5 1 = q11EdgeS003G011082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3113046645379431336601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH6)) = q11EdgeS003G011082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F02AtanDown ^ 2) 5 0 q11EdgeS003G011082F02AtanH6 q11EdgeS003G011082F02AtanH5 q11EdgeS003G011082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d5063aaa2087998 : q11EdgeS003G011082F02AtanH4 = N3.frac (13270166595952506039738527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanH4_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 4 2 = q11EdgeS003G011082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH4 = N3.frac (13270166595952506039738527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d5063aaa2087998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3113046645379431336601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3113046645379431336601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH5) = N3.frac (-3113046645379431336601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3113046645379431336601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270166595952506039738527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH5)) = N3.frac (13270166595952506039738527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270166595952506039738527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270166595952506039738527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH5)) = q11EdgeS003G011082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F02AtanDown ^ 2) 4 1 q11EdgeS003G011082F02AtanH5 q11EdgeS003G011082F02AtanH4 q11EdgeS003G011082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33fde7cb2db50a1f : q11EdgeS003G011082F02AtanH3 = N3.frac (144399487562523295946281405220046260939296167267535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanH3_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 3 3 = q11EdgeS003G011082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH3 = N3.frac (144399487562523295946281405220046260939296167267535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33fde7cb2db50a1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F02AtanH4 = N3.frac (13270166595952506039738527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d5063aaa2087998
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3113046645379431336601 : Int) * (13270166595952506039738527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41310647605156136554770459837965429520164926727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH4) = N3.frac (-41310647605156136554770459837965429520164926727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41310647605156136554770459837965429520164926727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144399487562523295946281405220046260939296167267535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH4)) = N3.frac (144399487562523295946281405220046260939296167267535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144399487562523295946281405220046260939296167267535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144399487562523295946281405220046260939296167267535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH4)) = q11EdgeS003G011082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F02AtanDown ^ 2) 3 2 q11EdgeS003G011082F02AtanH4 q11EdgeS003G011082F02AtanH3 q11EdgeS003G011082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea272877af5c5a1e : q11EdgeS003G011082F02AtanH2 = N3.frac (1222177404189665230077473862422426291778245414867399896920070136140762762093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanH2_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 2 4 = q11EdgeS003G011082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH2 = N3.frac (1222177404189665230077473862422426291778245414867399896920070136140762762093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea272877af5c5a1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F02AtanH3 = N3.frac (144399487562523295946281405220046260939296167267535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33fde7cb2db50a1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3113046645379431336601 : Int) * (144399487562523295946281405220046260939296167267535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-449522340351022064750261118483247938040185133480808211640592271004548535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH3) = N3.frac (-449522340351022064750261118483247938040185133480808211640592271004548535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-449522340351022064750261118483247938040185133480808211640592271004548535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222177404189665230077473862422426291778245414867399896920070136140762762093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH3)) = N3.frac (1222177404189665230077473862422426291778245414867399896920070136140762762093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222177404189665230077473862422426291778245414867399896920070136140762762093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222177404189665230077473862422426291778245414867399896920070136140762762093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH3)) = q11EdgeS003G011082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F02AtanDown ^ 2) 2 3 q11EdgeS003G011082F02AtanH3 q11EdgeS003G011082F02AtanH2 q11EdgeS003G011082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_553520270835c011 : q11EdgeS003G011082F02AtanH1 = N3.frac (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanH1_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 1 5 = q11EdgeS003G011082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH1 = N3.frac (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_553520270835c011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F02AtanH2 = N3.frac (1222177404189665230077473862422426291778245414867399896920070136140762762093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea272877af5c5a1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3113046645379431336601 : Int) * (1222177404189665230077473862422426291778245414867399896920070136140762762093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3804695268171178694201058393048357834780641168306416043838107470547646599293100478685595566265893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH2) = N3.frac (-3804695268171178694201058393048357834780641168306416043838107470547646599293100478685595566265893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3804695268171178694201058393048357834780641168306416043838107470547646599293100478685595566265893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH2)) = N3.frac (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH2)) = q11EdgeS003G011082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F02AtanDown ^ 2) 1 4 q11EdgeS003G011082F02AtanH2 q11EdgeS003G011082F02AtanH1 q11EdgeS003G011082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61e3b22d452dd0ec : q11EdgeS003G011082F02AtanH0 = N3.frac (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanH0_exact : hsum (-q11EdgeS003G011082F02AtanDown ^ 2) 0 6 = q11EdgeS003G011082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge8 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (-3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F02AtanH0 = N3.frac (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61e3b22d452dd0ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F02AtanH1 = N3.frac (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_553520270835c011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3113046645379431336601 : Int) * (2463260331220479966472049012232784334531343082153627533244994949564116136677346734797835614845479387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7668244310802142074786733347110066454840022388645311391537203335342378948180382868350784984718897643979707496892004143587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH1) = N3.frac (-7668244310802142074786733347110066454840022388645311391537203335342378948180382868350784984718897643979707496892004143587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7668244310802142074786733347110066454840022388645311391537203335342378948180382868350784984718897643979707496892004143587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH1)) = N3.frac (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F02AtanDown ^ 2)) * q11EdgeS003G011082F02AtanH1)) = q11EdgeS003G011082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F02AtanDown ^ 2) 0 5 q11EdgeS003G011082F02AtanH1 q11EdgeS003G011082F02AtanH0 q11EdgeS003G011082F02AtanH1_exact hBridge33
theorem q11EdgeS003G011082F02AtanP0_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_af64e1d8f07f91ba : q11EdgeS003G011082F02AtanP1 = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanP1_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP1 = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af64e1d8f07f91ba
  have hBridge2 : q11EdgeS003G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge10 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3113046645379431336601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02AtanP0 * (q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3113046645379431336601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3113046645379431336601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F02AtanP0 * (q11EdgeS003G011082F02AtanDown ^ 2)) = q11EdgeS003G011082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02AtanDown ^ 2) 0 q11EdgeS003G011082F02AtanP0 q11EdgeS003G011082F02AtanP1 q11EdgeS003G011082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ae0bede2a2f8ae6 : q11EdgeS003G011082F02AtanP2 = N3.frac (9691059416308130923971185646484821362233201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanP2_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP2 = N3.frac (9691059416308130923971185646484821362233201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ae0bede2a2f8ae6
  have hBridge2 : q11EdgeS003G011082F02AtanP1 = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af64e1d8f07f91ba
  have hBridge3 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge10 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3113046645379431336601 : Int) * (3113046645379431336601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9691059416308130923971185646484821362233201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02AtanP1 * (q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (9691059416308130923971185646484821362233201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9691059416308130923971185646484821362233201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9691059416308130923971185646484821362233201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F02AtanP1 * (q11EdgeS003G011082F02AtanDown ^ 2)) = q11EdgeS003G011082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02AtanDown ^ 2) 1 q11EdgeS003G011082F02AtanP1 q11EdgeS003G011082F02AtanP2 q11EdgeS003G011082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9fb8cd364a192564 : q11EdgeS003G011082F02AtanP3 = N3.frac (30168720006110776886498750566808217265780838127391506037688689801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanP3_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP3 = N3.frac (30168720006110776886498750566808217265780838127391506037688689801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9fb8cd364a192564
  have hBridge2 : q11EdgeS003G011082F02AtanP2 = N3.frac (9691059416308130923971185646484821362233201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ae0bede2a2f8ae6
  have hBridge3 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge10 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9691059416308130923971185646484821362233201 : Int) * (3113046645379431336601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30168720006110776886498750566808217265780838127391506037688689801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02AtanP2 * (q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (30168720006110776886498750566808217265780838127391506037688689801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30168720006110776886498750566808217265780838127391506037688689801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30168720006110776886498750566808217265780838127391506037688689801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F02AtanP2 * (q11EdgeS003G011082F02AtanDown ^ 2)) = q11EdgeS003G011082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02AtanDown ^ 2) 2 q11EdgeS003G011082F02AtanP2 q11EdgeS003G011082F02AtanP3 q11EdgeS003G011082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78771bb10db4b1cc : q11EdgeS003G011082F02AtanP4 = N3.frac (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanP4_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP4 = N3.frac (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78771bb10db4b1cc
  have hBridge2 : q11EdgeS003G011082F02AtanP3 = N3.frac (30168720006110776886498750566808217265780838127391506037688689801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9fb8cd364a192564
  have hBridge3 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge10 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30168720006110776886498750566808217265780838127391506037688689801 : Int) * (3113046645379431336601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02AtanP3 * (q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F02AtanP3 * (q11EdgeS003G011082F02AtanDown ^ 2)) = q11EdgeS003G011082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02AtanDown ^ 2) 3 q11EdgeS003G011082F02AtanP3 q11EdgeS003G011082F02AtanP4 q11EdgeS003G011082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b97e85a40795a07a : q11EdgeS003G011082F02AtanP5 = N3.frac (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanP5_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP5 = N3.frac (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b97e85a40795a07a
  have hBridge2 : q11EdgeS003G011082F02AtanP4 = N3.frac (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78771bb10db4b1cc
  have hBridge3 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge10 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93916632610414491240318422210408887316350659661349439542734200384943348696933906706401 : Int) * (3113046645379431336601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02AtanP4 * (q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F02AtanP4 * (q11EdgeS003G011082F02AtanDown ^ 2)) = q11EdgeS003G011082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02AtanDown ^ 2) 4 q11EdgeS003G011082F02AtanP4 q11EdgeS003G011082F02AtanP5 q11EdgeS003G011082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_170e1afe44512740 : q11EdgeS003G011082F02AtanP6 = N3.frac (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanP6_exact : (q11EdgeS003G011082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G011082F02AtanP6 = N3.frac (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_170e1afe44512740
  have hBridge2 : q11EdgeS003G011082F02AtanP5 = N3.frac (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b97e85a40795a07a
  have hBridge3 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55794682949 : Int) * (55794682949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3113046645379431336601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F02AtanDown ^ 2) = (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanDown) := pow_two q11EdgeS003G011082F02AtanDown
  have hBridge10 : (q11EdgeS003G011082F02AtanDown ^ 2) = N3.frac (3113046645379431336601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292366858093183337455489787117740295978487363671472835658052908500127480086189243570847076966811369112283001 : Int) * (3113046645379431336601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F02AtanP5 * (q11EdgeS003G011082F02AtanDown ^ 2)) = N3.frac (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F02AtanP5 * (q11EdgeS003G011082F02AtanDown ^ 2)) = q11EdgeS003G011082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F02AtanDown ^ 2) 5 q11EdgeS003G011082F02AtanP5 q11EdgeS003G011082F02AtanP6 q11EdgeS003G011082F02AtanP5_exact hBridge19
def q11EdgeS003G011082F02AtanSeries : QI := ⟨((7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Rat) / (45045 * 2 ^ 520)), ((7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G011082F02AtanShifted : QI := ⟨((7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Rat) / (45045 * 2 ^ 520)), ((7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G011082F02AtanPositive : QI := ⟨((4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G011082F02AtanValue : QI := ⟨((1671361960771 : Rat) / 1099511627776), ((1671361960773 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a1c3b7891ec31c03 : q11EdgeS003G011082F02AtanSeries.lo = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_421ed0d21b8a3d35 : q11EdgeS003G011082F02AtanSeries.hi = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanSeries_exact : atser q11EdgeS003G011082F02AtanRatio = q11EdgeS003G011082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082F02AtanRatio q11EdgeS003G011082F02AtanDown q11EdgeS003G011082F02AtanUp q11EdgeS003G011082F02AtanH0 q11EdgeS003G011082F02AtanP6 q11EdgeS003G011082F02AtanSeries
    q11EdgeS003G011082F02AtanDown_exact q11EdgeS003G011082F02AtanUp_exact q11EdgeS003G011082F02AtanH0_exact q11EdgeS003G011082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02AtanDown = N3.frac (55794682949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F02AtanUp = N3.frac (27897341475) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G011082F02AtanH0 = N3.frac (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61e3b22d452dd0ec
  have hBridge7 : q11EdgeS003G011082F02AtanP6 = N3.frac (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_170e1afe44512740
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55794682949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55794682949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (55794682949 : Int) * (8939827583260336121082973197643326078097590549764614160566697467078001631340174356523370364130958688281424783388678060404253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (498794845626735353602996964084774092513278677804935253668134663343618466473129810188601539375589521928079017475162294216487566906182097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanH0) = N3.frac (498794845626735353602996964084774092513278677804935253668134663343618466473129810188601539375589521928079017475162294216487566906182097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55794682949 : Int) * (910151666807108633779846766556324164648326231514288198793993682726812462415994659481306108128304561414140383252897950916001419601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) = N3.frac (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) / (13 : Rat)) = N3.frac (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((498794845626735353602996964084774092513278677804935253668134663343618466473129810188601539375589521928079017475162294216487566906182097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanH0) - ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) / (13 : Rat))) = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((498794845626735353602996964084774092513278677804935253668134663343618466473129810188601539375589521928079017475162294216487566906182097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (50781623685006513361147101805812923317420636170859682215123161693251399121882400572236691095435864817012461768972790456810063337471709083349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7839077578395095285516488793026531533591941835747520789272211640753803371759002214829808117172993278678320930403141345974258596632518477194785127002565018708221 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanH0) + ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) / (13 : Rat))) = N3.frac (7839077578395095285516488793026531533591941835747520789272211640753803371759002214829808117172993278678320930403141345974258596632518477194785127002565018708221) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27897341475 : Int) * 1099511627776 - (55794682949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G011082F02AtanUp - q11EdgeS003G011082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7839077578395095285516488793026531533591941835747520789272211640753803371759002214829808117172993278678320930403141345974258596632518477194785127002565018708221 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanH0) + ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F02AtanUp - q11EdgeS003G011082F02AtanDown)) = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082F02AtanSeries.lo = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1c3b7891ec31c03
  have hBridge52 : q11EdgeS003G011082F02AtanSeries.hi = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_421ed0d21b8a3d35
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanH0) - ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) / (13 : Rat))) = q11EdgeS003G011082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanH0) + ((q11EdgeS003G011082F02AtanDown * q11EdgeS003G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F02AtanUp - q11EdgeS003G011082F02AtanDown)) = q11EdgeS003G011082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7b5b0c1624666571 : q11EdgeS003G011082F02AtanShifted.lo = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75fe14a5c1b2e5e2 : q11EdgeS003G011082F02AtanShifted.hi = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanShifted_exact : atanS q11EdgeS003G011082F02AtanReduced = q11EdgeS003G011082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082F02AtanReduced q11EdgeS003G011082F02AtanRatio q11EdgeS003G011082F02AtanIndex q11EdgeS003G011082F02AtanSeries q11EdgeS003G011082F02AtanShifted
    q11EdgeS003G011082F02AtanIndex_exact q11EdgeS003G011082F02AtanRatio_exact q11EdgeS003G011082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02AtanSeries.lo = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1c3b7891ec31c03
  have hBridge5 : q11EdgeS003G011082F02AtanSeries.hi = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_421ed0d21b8a3d35
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082F02AtanSeries.lo) = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082F02AtanSeries.hi) = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082F02AtanShifted.lo = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b5b0c1624666571
  have hBridge17 : q11EdgeS003G011082F02AtanShifted.hi = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75fe14a5c1b2e5e2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082F02AtanSeries.lo) = q11EdgeS003G011082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082F02AtanSeries.hi) = q11EdgeS003G011082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_51b195207cd734c3 : q11EdgeS003G011082F02AtanPositive.lo = N3.frac (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f609c6933ad88c3 : q11EdgeS003G011082F02AtanPositive.hi = N3.frac (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F02AtanPositive_exact : atanP q11EdgeS003G011082F02AtanMagnitude = q11EdgeS003G011082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082F02AtanMagnitude q11EdgeS003G011082F02AtanReduced q11EdgeS003G011082F02AtanShifted q11EdgeS003G011082F02AtanPositive
    q11EdgeS003G011082F02AtanReduced_exact q11EdgeS003G011082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02AtanMagnitude = N3.frac (96376858408107494861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (96376858408107494861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91486217761232494860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082F02AtanShifted.lo = N3.frac (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b5b0c1624666571
  have hBridge24 : q11EdgeS003G011082F02AtanShifted.hi = N3.frac (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75fe14a5c1b2e5e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7839077578535714448965472663089115580807975011989966392608555266244254097005327084804944459531312467090815926244035750086622357960843931259258667814186859686141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F02AtanShifted.hi) = N3.frac (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7839077578395094933599836655931393940842526321463962199547202976696205620955491680597612202527957313078051639032598164077898537651080611501046198323621071099651 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F02AtanShifted.lo) = N3.frac (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082F02AtanPositive.lo = N3.frac (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b195207cd734c3
  have hBridge46 : q11EdgeS003G011082F02AtanPositive.hi = N3.frac (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f609c6933ad88c3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F02AtanShifted.hi) = q11EdgeS003G011082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F02AtanShifted.lo) = q11EdgeS003G011082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082F02AtanValue_exact : atanI q11EdgeS003G011082F02AtanArgument = q11EdgeS003G011082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082F02AtanArgument q11EdgeS003G011082F02AtanMagnitude q11EdgeS003G011082F02AtanPositive q11EdgeS003G011082F02AtanValue
    q11EdgeS003G011082F02AtanMagnitude_exact q11EdgeS003G011082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02AtanArgument = N3.frac (96376858408107494861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (96376858408107494861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96376858408107494861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F02AtanPositive.lo = N3.frac (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b195207cd734c3
  have hBridge10 : q11EdgeS003G011082F02AtanPositive.hi = N3.frac (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f609c6933ad88c3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671361960771 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310582844913577482260823036678567204969314264960812119068640497693033685126121964515923282286016255843796272371483711599969309092487339928028653069846329280112748749737951232 rfl
  have hInt13 : (4482756056672787205495221764683471011026847732754228054638458960408905181000870706864400318958707014610941323637603994620444922262920312604460406880346194782559345854388186807 : Int) * 1099511627776 < ((1671361960771 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2638414753740056728434059561193416871262658554319384949776856695824773252054849341978414743890390799333437541359035156372234517329700810673715017435422509119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G011082F02AtanPositive.lo) = N3.frac (1671361960771) 1099511627776 := root129_rdn_cert (1671361960771 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671361960773 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 310590241352971858410105450870846217374453127173466353038619659665753705451321138120361625073070721650951115200091609289329035912040465054654487581235340985878453218101428223 rfl
  have hInt17 : (4482756056675469309913760774419707200420727584939716900210760950389325035288309469920294488551444664455729227132351645474195238905230196826184304229974335787843340390996562249 : Int) * 1099511627776 ≤ (1671361960773 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2638407357300662352284777147001137858857519692106730715806877533852053231729650168373976401103336333526282698530427258682874790510147685547089182924033497414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G011082F02AtanPositive.hi) = N3.frac (1671361960773) 1099511627776 := root129_rup_cert (1671361960773 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082F02AtanValue.lo = N3.frac (1671361960771) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082F02AtanValue.hi = N3.frac (1671361960773) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671361960771 : Int) * 1099511627776 = (1671361960771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082F02AtanPositive.lo) = q11EdgeS003G011082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671361960773 : Int) * 1099511627776 = (1671361960773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082F02AtanPositive.hi) = q11EdgeS003G011082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082F02 : EV := ⟨⟨((444186491097 : Rat) / 137438953472), ((444186491117 : Rat) / 137438953472)⟩, ⟨((1743441438529 : Rat) / 1099511627776), ((3486882877123 : Rat) / 2199023255552)⟩, ⟨((1671361960771 : Rat) / 1099511627776), ((1671361960773 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082F02AtU_exact : edge q11EdgeS003G011082F02U q11EdgeS003G011082Y = q11EdgeS003G011082F02 := by
  refine q11Edge082_exact q11EdgeS003G011082F02U q11EdgeS003G011082Y q11EdgeS003G011082F02LogArgument q11EdgeS003G011082F02AtanArgument q11EdgeS003G011082F02LogValue q11EdgeS003G011082F02AtanValue q11EdgeS003G011082F02
    q11EdgeS003G011082F02LogArgument_exact q11EdgeS003G011082F02AtanArgument_exact q11EdgeS003G011082F02LogValue_exact q11EdgeS003G011082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F02U = N3.frac (96376858408107494861) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (96376858408107494861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96376858408107494861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082F02LogValue.lo = N3.frac (1743441438529) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G011082F02LogValue.hi = N3.frac (3486882877123) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1743441438529 : Int) * (1099511627776 : Int) = (1743441438529 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) = N3.frac (1743441438529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3486882877123 : Int) * (2199023255552 : Int) = (3486882877123 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) = N3.frac (3486882877123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082F02AtanValue.lo = N3.frac (1671361960771) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082F02AtanValue.hi = N3.frac (1671361960773) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1743441438529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (643929810753 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) - (1 : Rat)) = N3.frac (643929810753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (96376858408107494861 : Int) * (643929810753 : Int) * (21731598231112155838881464320000 : Int) = (62059932195701336006724650040333 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) - (1 : Rat))) = N3.frac (62059932195701336006724650040333) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1671361960771 : Int) * (543289955777803895972036608 : Int) = (204350768524683795343515625 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.lo) = N3.frac (204350768524683795343515625) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((62059932195701336006724650040333 : Int) * 543289955777803895972036608 + (204350768524683795343515625 : Int) * 21731598231112155838881464320000) * (21731598231112155838881464320000 : Int) = (70233962936688687820465275040333 : Int) * 21731598231112155838881464320000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.lo)) = N3.frac (70233962936688687820465275040333) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3486882877123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1287859621571 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) - (1 : Rat)) = N3.frac (1287859621571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (96376858408107494861 : Int) * (1287859621571 : Int) * (43463196462224311677762928640000 : Int) = (124119864397667167809976287246631 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) - (1 : Rat))) = N3.frac (124119864397667167809976287246631) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1671361960773 : Int) * (543289955777803895972036608 : Int) = (204350768524928327375859375 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.hi) = N3.frac (204350768524928327375859375) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((124119864397667167809976287246631 : Int) * 543289955777803895972036608 + (204350768524928327375859375 : Int) * 43463196462224311677762928640000) * (43463196462224311677762928640000 : Int) = (140467925879661434000045037246631 : Int) * 43463196462224311677762928640000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.hi)) = N3.frac (140467925879661434000045037246631) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21731598231112155838881464320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3553491928776 : Int) * 21731598231112155838881464320000 ≤ (70233962936688687820465275040333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17987913358895264368055610769408 rfl
  have hInt80 : (70233962936688687820465275040333 : Int) * 1099511627776 < ((3553491928776 : Int)+1) * 21731598231112155838881464320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743684872216891470825853550591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.lo))) = N3.frac (3553491928776) 1099511627776 := root129_rdn_cert (3553491928776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3553491928936 : Int)-1) * 43463196462224311677762928640000 < (140467925879661434000045037246631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34722824693474321765443783622655 rfl
  have hInt84 : (140467925879661434000045037246631 : Int) * 1099511627776 ≤ (3553491928936 : Int) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8740371768749989912319145017344 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.hi))) = N3.frac (3553491928936) 1099511627776 := root129_rup_cert (3553491928936 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082F02.g.lo = N3.frac (444186491097) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3553491928776 : Int) * 137438953472 = (444186491097 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.lo))) = q11EdgeS003G011082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082F02.g.hi = N3.frac (444186491117) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3553491928936 : Int) * 137438953472 = (444186491117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F02AtanValue.hi))) = q11EdgeS003G011082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082F02.l.lo = N3.frac (1743441438529) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1743441438529 : Int) * 1099511627776 = (1743441438529 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.lo) = q11EdgeS003G011082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082F02.l.hi = N3.frac (3486882877123) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3486882877123 : Int) * 2199023255552 = (3486882877123 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F02LogValue.hi) = q11EdgeS003G011082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082F02.a.lo = N3.frac (1671361960771) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1671361960771 : Int) * 1099511627776 = (1671361960771 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082F02AtanValue.lo = q11EdgeS003G011082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082F02.a.hi = N3.frac (1671361960773) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1671361960773 : Int) * 1099511627776 = (1671361960773 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082F02AtanValue.hi = q11EdgeS003G011082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082F02_exact : edge (q11EdgeS003G011082X + frequencyEdge 2) q11EdgeS003G011082Y = q11EdgeS003G011082F02 := by
  rw [q11EdgeS003G011082F02U_exact]
  exact q11EdgeS003G011082F02AtU_exact

end Li2Lean.P0.Q11Data
end
