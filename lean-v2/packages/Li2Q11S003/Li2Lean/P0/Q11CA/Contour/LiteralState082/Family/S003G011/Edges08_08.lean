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
def q11EdgeS003G011082P08U : Rat := ((22258957962153326111 : Rat) / 19764773452254445000)
def q11EdgeS003G011082P08LogArgument : Rat := ((519379575497774870809741025460314384321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082P08AtanArgument : Rat := ((22258957962153326111 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082P08U_exact : q11EdgeS003G011082X - pinnedEdge 8 = q11EdgeS003G011082P08U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (40 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (22258957962153326111 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 8) = N3.frac (22258957962153326111) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P08U = N3.frac (22258957962153326111) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22258957962153326111 : Int) * 19764773452254445000 = (22258957962153326111 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 8) = q11EdgeS003G011082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P08LogArgument_exact : q11EdgeS003G011082P08U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P08LogArgument := by
  have hBridge1 : q11EdgeS003G011082P08U = N3.frac (22258957962153326111) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22258957962153326111 : Int) * (22258957962153326111 : Int) * (390646269618942091866053022258025000000 : Int) = (495461209560908952362475400460314384321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082P08U * q11EdgeS003G011082P08U) = N3.frac (495461209560908952362475400460314384321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08U ^ 2) = (q11EdgeS003G011082P08U * q11EdgeS003G011082P08U) := pow_two q11EdgeS003G011082P08U
  have hBridge8 : (q11EdgeS003G011082P08U ^ 2) = N3.frac (495461209560908952362475400460314384321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((495461209560908952362475400460314384321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (519379575497774870809741025460314384321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P08U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P08LogArgument = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (519379575497774870809741025460314384321 : Int) * 390646269618942091866053022258025000000 = (519379575497774870809741025460314384321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082P08U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P08AtanArgument_exact : q11EdgeS003G011082P08U / q11EdgeS003G011082Y = q11EdgeS003G011082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P08U = N3.frac (22258957962153326111) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22258957962153326111 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (22258957962153326111 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P08U / q11EdgeS003G011082Y) = N3.frac (22258957962153326111) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P08AtanArgument = N3.frac (22258957962153326111) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22258957962153326111 : Int) * 4890640646875000000 = (22258957962153326111 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082P08U / q11EdgeS003G011082Y) = q11EdgeS003G011082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P08LogK : Int := 0
def q11EdgeS003G011082P08LogDown : Rat := ((1461843941441 : Rat) / 1099511627776)
def q11EdgeS003G011082P08LogUp : Rat := ((730921970721 : Rat) / 549755813888)
def q11EdgeS003G011082P08LogY : Rat := ((362332313665 : Rat) / 2561355569217)
theorem q11EdgeS003G011082P08LogK_exact : logRed q11EdgeS003G011082P08LogArgument = q11EdgeS003G011082P08LogK := by
  have hBridge1 : q11EdgeS003G011082P08LogArgument = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (73182850151979679886537441750799470081 : Int) * 519379575497774870809741025460314384321 + (-97299476794515945123044305576458546183 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P08LogArgument.num = (519379575497774870809741025460314384321 : Int) ∧ q11EdgeS003G011082P08LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (73182850151979679886537441750799470081) (-97299476794515945123044305576458546183) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 519379575497774870809741025460314384321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (519379575497774870809741025460314384321 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 519379575497774870809741025460314384321 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (519379575497774870809741025460314384321 : Int) * 1 * (390646269618942091866053022258025000000 : Int) = (519379575497774870809741025460314384321 : Int) * 390646269618942091866053022258025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P08LogArgument / pow2z (0 : Int)) = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (519379575497774870809741025460314384321 : Int) * 3 ≤ (4 : Int) * 390646269618942091866053022258025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4446351982443755034989012651156847037 rfl
  have hBridge42 : (q11EdgeS003G011082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt45 : (2 : Int) * 390646269618942091866053022258025000000 ≤ (519379575497774870809741025460314384321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 776846187255440428697117031864893152963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 128 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 519379575497774870809741025460314384321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G011082P08LogDown_exact : rdn (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK) = q11EdgeS003G011082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogArgument = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519379575497774870809741025460314384321 : Int) * 1 * (390646269618942091866053022258025000000 : Int) = (519379575497774870809741025460314384321 : Int) * 390646269618942091866053022258025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK) = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390646269618942091866053022258025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1461843941441 : Int) * 390646269618942091866053022258025000000 ≤ (519379575497774870809741025460314384321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188452943798005415316360701175937500096 rfl
  have hInt18 : (519379575497774870809741025460314384321 : Int) * 1099511627776 < ((1461843941441 : Int)+1) * 390646269618942091866053022258025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202193325820936676549692321082087499903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK)) = N3.frac (1461843941441) 1099511627776 := root129_rdn_cert (1461843941441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P08LogDown = N3.frac (1461843941441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461843941441 : Int) * 1099511627776 = (1461843941441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK)) = q11EdgeS003G011082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P08LogUp_exact : rup (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK) = q11EdgeS003G011082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogArgument = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519379575497774870809741025460314384321 : Int) * 1 * (390646269618942091866053022258025000000 : Int) = (519379575497774870809741025460314384321 : Int) * 390646269618942091866053022258025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK) = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390646269618942091866053022258025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1461843941442 : Int)-1) * 390646269618942091866053022258025000000 < (519379575497774870809741025460314384321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188452943798005415316360701175937500095 rfl
  have hInt18 : (519379575497774870809741025460314384321 : Int) * 1099511627776 ≤ (1461843941442 : Int) * 390646269618942091866053022258025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202193325820936676549692321082087499904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK)) = N3.frac (1461843941442) 1099511627776 := root129_rup_cert (1461843941442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P08LogUp = N3.frac (730921970721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461843941442 : Int) * 549755813888 = (730921970721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P08LogArgument / pow2z q11EdgeS003G011082P08LogK)) = q11EdgeS003G011082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P08LogY_exact : logCoordinate q11EdgeS003G011082P08LogDown = q11EdgeS003G011082P08LogY := by
  have hBridge1 : q11EdgeS003G011082P08LogDown = N3.frac (1461843941441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1461843941441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (362332313665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P08LogDown - (1 : Rat)) = N3.frac (362332313665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1461843941441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2561355569217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P08LogDown + (1 : Rat)) = N3.frac (2561355569217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362332313665 : Int) * 1099511627776 * (2561355569217 : Int) = (362332313665 : Int) * 1099511627776 * (2561355569217 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P08LogDown - (1 : Rat)) / (q11EdgeS003G011082P08LogDown + (1 : Rat))) = N3.frac (362332313665) (2561355569217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P08LogDown = ((q11EdgeS003G011082P08LogDown - (1 : Rat)) / (q11EdgeS003G011082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P08LogDown = N3.frac (362332313665) (2561355569217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt23 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362332313665 : Int) * 2561355569217 = (362332313665 : Int) * 2561355569217 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P08LogDown = q11EdgeS003G011082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P08LogH0 : Rat := ((44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588 : Rat) / 44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313)
def q11EdgeS003G011082P08LogH1 : Rat := ((2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699 : Rat) / 6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217)
def q11EdgeS003G011082P08LogH2 : Rat := ((1050391547816413360067494352507350819595238398199411712128332238354043656928 : Rat) / 5176791397446659101814353035896237074889767556699157409969420356266241672765)
def q11EdgeS003G011082P08LogH3 : Rat := ((160312471842144418823014539615488516063048942425277 : Rat) / 1104711709430738830743855375113301327389346915222639)
def q11EdgeS003G011082P08LogH4 : Rat := ((2716575119306698161833852 : Rat) / 24055321957182787619307993)
def q11EdgeS003G011082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P08LogP1 : Rat := ((131284705525831945732225 : Rat) / 6560542351958942077993089)
def q11EdgeS003G011082P08LogP2 : Rat := ((17235673905004409026561571389787617391403450625 : Rat) / 43040715951846967431578780848570181586597931761921)
def q11EdgeS003G011082P08LogP3 : Rat := ((2262780373157769808226078021348988507505694152009931491275607258890625 : Rat) / 282370439860726860098964711048885658630350957638135858725604746705431363969)
def q11EdgeS003G011082P08LogP4 : Rat := ((297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625 : Rat) / 1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241)
def q11EdgeS003G011082P08LogP5 : Rat := ((39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625 : Rat) / 12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449)
def q11EdgeS003G011082P08LogP6 : Rat := ((5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625 : Rat) / 79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961)
theorem q11EdgeS003G011082P08LogH6_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 6 0 = q11EdgeS003G011082P08LogH6 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P08LogH5_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 5 1 = q11EdgeS003G011082P08LogH5 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131284705525831945732225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6560542351958942077993089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH6)) = q11EdgeS003G011082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 5 0 q11EdgeS003G011082P08LogH6 q11EdgeS003G011082P08LogH5 q11EdgeS003G011082P08LogH6_exact hBridge32
theorem q11EdgeS003G011082P08LogH4_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 4 2 = q11EdgeS003G011082P08LogH4 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH4 = N3.frac (2716575119306698161833852) (24055321957182787619307993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72165965871548362857923979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131284705525831945732225 : Int) * (1 : Int) * (72165965871548362857923979 : Int) = (131284705525831945732225 : Int) * 6560542351958942077993089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH5) = N3.frac (131284705525831945732225) (72165965871548362857923979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72165965871548362857923979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24055321957182787619307993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72165965871548362857923979 + (131284705525831945732225 : Int) * 9) * (24055321957182787619307993 : Int) = (2716575119306698161833852 : Int) * 9 * 72165965871548362857923979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH5)) = N3.frac (2716575119306698161833852) (24055321957182787619307993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24055321957182787619307993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24055321957182787619307993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2716575119306698161833852 : Int) * 24055321957182787619307993 = (2716575119306698161833852 : Int) * 24055321957182787619307993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH5)) = q11EdgeS003G011082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 4 1 q11EdgeS003G011082P08LogH5 q11EdgeS003G011082P08LogH4 q11EdgeS003G011082P08LogH5_exact hBridge32
theorem q11EdgeS003G011082P08LogH3_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 3 3 = q11EdgeS003G011082P08LogH3 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH3 = N3.frac (160312471842144418823014539615488516063048942425277) (1104711709430738830743855375113301327389346915222639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P08LogH4 = N3.frac (2716575119306698161833852) (24055321957182787619307993) := rfl
  have hInt19 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24055321957182787619307993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157815958490105547249122196444757332484192416460377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131284705525831945732225 : Int) * (2716575119306698161833852 : Int) * (157815958490105547249122196444757332484192416460377 : Int) = (356644764576981653413191881533026225550932280700 : Int) * 6560542351958942077993089 * 24055321957182787619307993 := rfl
  have hBridge23 : ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH4) = N3.frac (356644764576981653413191881533026225550932280700) (157815958490105547249122196444757332484192416460377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157815958490105547249122196444757332484192416460377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1104711709430738830743855375113301327389346915222639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157815958490105547249122196444757332484192416460377 + (356644764576981653413191881533026225550932280700 : Int) * 7) * (1104711709430738830743855375113301327389346915222639 : Int) = (160312471842144418823014539615488516063048942425277 : Int) * 7 * 157815958490105547249122196444757332484192416460377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH4)) = N3.frac (160312471842144418823014539615488516063048942425277) (1104711709430738830743855375113301327389346915222639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1104711709430738830743855375113301327389346915222639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1104711709430738830743855375113301327389346915222639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160312471842144418823014539615488516063048942425277 : Int) * 1104711709430738830743855375113301327389346915222639 = (160312471842144418823014539615488516063048942425277 : Int) * 1104711709430738830743855375113301327389346915222639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH4)) = q11EdgeS003G011082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 3 2 q11EdgeS003G011082P08LogH4 q11EdgeS003G011082P08LogH3 q11EdgeS003G011082P08LogH4_exact hBridge32
theorem q11EdgeS003G011082P08LogH2_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 2 4 = q11EdgeS003G011082P08LogH2 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH2 = N3.frac (1050391547816413360067494352507350819595238398199411712128332238354043656928) (5176791397446659101814353035896237074889767556699157409969420356266241672765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P08LogH3 = N3.frac (160312471842144418823014539615488516063048942425277) (1104711709430738830743855375113301327389346915222639) := rfl
  have hInt19 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1104711709430738830743855375113301327389346915222639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1035358279489331820362870607179247414977953511339831481993884071253248334553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131284705525831945732225 : Int) * (160312471842144418823014539615488516063048942425277 : Int) * (1035358279489331820362870607179247414977953511339831481993884071253248334553 : Int) = (3006653665416307940924749065620680923456977371916046026889633420159064475 : Int) * 6560542351958942077993089 * 1104711709430738830743855375113301327389346915222639 := rfl
  have hBridge23 : ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH3) = N3.frac (3006653665416307940924749065620680923456977371916046026889633420159064475) (1035358279489331820362870607179247414977953511339831481993884071253248334553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1035358279489331820362870607179247414977953511339831481993884071253248334553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5176791397446659101814353035896237074889767556699157409969420356266241672765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1035358279489331820362870607179247414977953511339831481993884071253248334553 + (3006653665416307940924749065620680923456977371916046026889633420159064475 : Int) * 5) * (5176791397446659101814353035896237074889767556699157409969420356266241672765 : Int) = (1050391547816413360067494352507350819595238398199411712128332238354043656928 : Int) * 5 * 1035358279489331820362870607179247414977953511339831481993884071253248334553 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH3)) = N3.frac (1050391547816413360067494352507350819595238398199411712128332238354043656928) (5176791397446659101814353035896237074889767556699157409969420356266241672765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5176791397446659101814353035896237074889767556699157409969420356266241672765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5176791397446659101814353035896237074889767556699157409969420356266241672765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1050391547816413360067494352507350819595238398199411712128332238354043656928 : Int) * 5176791397446659101814353035896237074889767556699157409969420356266241672765 = (1050391547816413360067494352507350819595238398199411712128332238354043656928 : Int) * 5176791397446659101814353035896237074889767556699157409969420356266241672765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH3)) = q11EdgeS003G011082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 2 3 q11EdgeS003G011082P08LogH3 q11EdgeS003G011082P08LogH2 q11EdgeS003G011082P08LogH3_exact hBridge32
theorem q11EdgeS003G011082P08LogH1_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 1 5 = q11EdgeS003G011082P08LogH1 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH1 = N3.frac (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699) (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P08LogH2 = N3.frac (1050391547816413360067494352507350819595238398199411712128332238354043656928) (5176791397446659101814353035896237074889767556699157409969420356266241672765) := rfl
  have hInt19 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5176791397446659101814353035896237074889767556699157409969420356266241672765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131284705525831945732225 : Int) * (1050391547816413360067494352507350819595238398199411712128332238354043656928 : Int) * (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) = (27580069008380130700701573461248544382589210608417114268463522924017115693998426841230516330820960 : Int) * 6560542351958942077993089 * 5176791397446659101814353035896237074889767556699157409969420356266241672765 := rfl
  have hBridge23 : ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH2) = N3.frac (27580069008380130700701573461248544382589210608417114268463522924017115693998426841230516330820960) (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 + (27580069008380130700701573461248544382589210608417114268463522924017115693998426841230516330820960 : Int) * 3) * (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) = (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699 : Int) * 3 * 6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH2)) = N3.frac (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699) (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699 : Int) * 6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 = (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699 : Int) * 6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH2)) = q11EdgeS003G011082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 1 4 q11EdgeS003G011082P08LogH2 q11EdgeS003G011082P08LogH1 q11EdgeS003G011082P08LogH2_exact hBridge32
theorem q11EdgeS003G011082P08LogH0_exact : hsum (q11EdgeS003G011082P08LogY ^ 2) 0 6 = q11EdgeS003G011082P08LogH0 := by
  have hBridge1 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt2 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge6 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge8 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P08LogH0 = N3.frac (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588) (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P08LogH1 = N3.frac (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699) (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217) := rfl
  have hInt19 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131284705525831945732225 : Int) * (2291750683022081690761830266765675343100321603369415273032020956669817963814599574665517790295455699 : Int) * (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) = (300871813559178224044224949110428498496044599086961757069394499408518559005423027559215949067877881946404153865594604200275 : Int) * 6560542351958942077993089 * 6792511842041104680183386079913280396153197178282994476290672301237402544361803443472861821893904217 := rfl
  have hBridge23 : ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH1) = N3.frac (300871813559178224044224949110428498496044599086961757069394499408518559005423027559215949067877881946404153865594604200275) (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 + (300871813559178224044224949110428498496044599086961757069394499408518559005423027559215949067877881946404153865594604200275 : Int) * 1) * (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) = (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588 : Int) * 1 * 44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH1)) = N3.frac (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588) (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588 : Int) * 44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 = (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588 : Int) * 44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P08LogY ^ 2) * q11EdgeS003G011082P08LogH1)) = q11EdgeS003G011082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 0 5 q11EdgeS003G011082P08LogH1 q11EdgeS003G011082P08LogH0 q11EdgeS003G011082P08LogH1_exact hBridge32
theorem q11EdgeS003G011082P08LogP0_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P08LogP0 := by
  have hBridge1 : q11EdgeS003G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P08LogP1_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P08LogP1 := by
  have hBridge1 : q11EdgeS003G011082P08LogP1 = N3.frac (131284705525831945732225) (6560542351958942077993089) := rfl
  have hBridge2 : q11EdgeS003G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt4 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge8 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge10 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131284705525831945732225 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 1 * 6560542351958942077993089 := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogP0 * (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131284705525831945732225 : Int) * 6560542351958942077993089 = (131284705525831945732225 : Int) * 6560542351958942077993089 := rfl
  have hBridge19 : (q11EdgeS003G011082P08LogP0 * (q11EdgeS003G011082P08LogY ^ 2)) = q11EdgeS003G011082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 0 q11EdgeS003G011082P08LogP0 q11EdgeS003G011082P08LogP1 q11EdgeS003G011082P08LogP0_exact hBridge19
theorem q11EdgeS003G011082P08LogP2_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P08LogP2 := by
  have hBridge1 : q11EdgeS003G011082P08LogP2 = N3.frac (17235673905004409026561571389787617391403450625) (43040715951846967431578780848570181586597931761921) := rfl
  have hBridge2 : q11EdgeS003G011082P08LogP1 = N3.frac (131284705525831945732225) (6560542351958942077993089) := rfl
  have hBridge3 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt4 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge8 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge10 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge9.trans hBridge8
  have hInt11 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43040715951846967431578780848570181586597931761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131284705525831945732225 : Int) * (131284705525831945732225 : Int) * (43040715951846967431578780848570181586597931761921 : Int) = (17235673905004409026561571389787617391403450625 : Int) * 6560542351958942077993089 * 6560542351958942077993089 := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogP1 * (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (17235673905004409026561571389787617391403450625) (43040715951846967431578780848570181586597931761921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43040715951846967431578780848570181586597931761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43040715951846967431578780848570181586597931761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17235673905004409026561571389787617391403450625 : Int) * 43040715951846967431578780848570181586597931761921 = (17235673905004409026561571389787617391403450625 : Int) * 43040715951846967431578780848570181586597931761921 := rfl
  have hBridge19 : (q11EdgeS003G011082P08LogP1 * (q11EdgeS003G011082P08LogY ^ 2)) = q11EdgeS003G011082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 1 q11EdgeS003G011082P08LogP1 q11EdgeS003G011082P08LogP2 q11EdgeS003G011082P08LogP1_exact hBridge19
theorem q11EdgeS003G011082P08LogP3_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P08LogP3 := by
  have hBridge1 : q11EdgeS003G011082P08LogP3 = N3.frac (2262780373157769808226078021348988507505694152009931491275607258890625) (282370439860726860098964711048885658630350957638135858725604746705431363969) := rfl
  have hBridge2 : q11EdgeS003G011082P08LogP2 = N3.frac (17235673905004409026561571389787617391403450625) (43040715951846967431578780848570181586597931761921) := rfl
  have hBridge3 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt4 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge8 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge10 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge9.trans hBridge8
  have hInt11 : (43040715951846967431578780848570181586597931761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282370439860726860098964711048885658630350957638135858725604746705431363969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17235673905004409026561571389787617391403450625 : Int) * (131284705525831945732225 : Int) * (282370439860726860098964711048885658630350957638135858725604746705431363969 : Int) = (2262780373157769808226078021348988507505694152009931491275607258890625 : Int) * 43040715951846967431578780848570181586597931761921 * 6560542351958942077993089 := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogP2 * (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (2262780373157769808226078021348988507505694152009931491275607258890625) (282370439860726860098964711048885658630350957638135858725604746705431363969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282370439860726860098964711048885658630350957638135858725604746705431363969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282370439860726860098964711048885658630350957638135858725604746705431363969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2262780373157769808226078021348988507505694152009931491275607258890625 : Int) * 282370439860726860098964711048885658630350957638135858725604746705431363969 = (2262780373157769808226078021348988507505694152009931491275607258890625 : Int) * 282370439860726860098964711048885658630350957638135858725604746705431363969 := rfl
  have hBridge19 : (q11EdgeS003G011082P08LogP2 * (q11EdgeS003G011082P08LogY ^ 2)) = q11EdgeS003G011082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 2 q11EdgeS003G011082P08LogP2 q11EdgeS003G011082P08LogP3 q11EdgeS003G011082P08LogP2_exact hBridge19
theorem q11EdgeS003G011082P08LogP4_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P08LogP4 := by
  have hBridge1 : q11EdgeS003G011082P08LogP4 = N3.frac (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625) (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241) := rfl
  have hBridge2 : q11EdgeS003G011082P08LogP3 = N3.frac (2262780373157769808226078021348988507505694152009931491275607258890625) (282370439860726860098964711048885658630350957638135858725604746705431363969) := rfl
  have hBridge3 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt4 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge8 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge10 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge9.trans hBridge8
  have hInt11 : (282370439860726860098964711048885658630350957638135858725604746705431363969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2262780373157769808226078021348988507505694152009931491275607258890625 : Int) * (131284705525831945732225 : Int) * (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 : Int) = (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625 : Int) * 282370439860726860098964711048885658630350957638135858725604746705431363969 * 6560542351958942077993089 := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogP3 * (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625) (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625 : Int) * 1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 = (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625 : Int) * 1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 := rfl
  have hBridge19 : (q11EdgeS003G011082P08LogP3 * (q11EdgeS003G011082P08LogY ^ 2)) = q11EdgeS003G011082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 3 q11EdgeS003G011082P08LogP3 q11EdgeS003G011082P08LogP4 q11EdgeS003G011082P08LogP3_exact hBridge19
theorem q11EdgeS003G011082P08LogP5_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P08LogP5 := by
  have hBridge1 : q11EdgeS003G011082P08LogP5 = N3.frac (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625) (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449) := rfl
  have hBridge2 : q11EdgeS003G011082P08LogP4 = N3.frac (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625) (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241) := rfl
  have hBridge3 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt4 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge8 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge10 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge9.trans hBridge8
  have hInt11 : (1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297068454959649934113107475197029261772305472433478377337193008508989512588482411156812890625 : Int) * (131284705525831945732225 : Int) * (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 : Int) = (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625 : Int) * 1852503229647574003686378021794531017132690139531725766261092445792018875735037302765325951425610241 * 6560542351958942077993089 := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogP4 * (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625) (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625 : Int) * 12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 = (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625 : Int) * 12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 := rfl
  have hBridge19 : (q11EdgeS003G011082P08LogP4 * (q11EdgeS003G011082P08LogY ^ 2)) = q11EdgeS003G011082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 4 q11EdgeS003G011082P08LogP4 q11EdgeS003G011082P08LogP5 q11EdgeS003G011082P08LogP4_exact hBridge19
theorem q11EdgeS003G011082P08LogP6_exact : (q11EdgeS003G011082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P08LogP6 := by
  have hBridge1 : q11EdgeS003G011082P08LogP6 = N3.frac (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625) (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961) := rfl
  have hBridge2 : q11EdgeS003G011082P08LogP5 = N3.frac (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625) (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449) := rfl
  have hBridge3 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hInt4 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge8 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge10 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge9.trans hBridge8
  have hInt11 : (12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39000544630391512190407322321183630191008177084105125797658262473429003358682355790909425797878546412713334462890625 : Int) * (131284705525831945732225 : Int) * (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 : Int) = (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625 : Int) * 12153425895243631352118266306712322374655820551054039677947082945814962095798389005976442124718176783507807170272318405624449 * 6560542351958942077993089 := rfl
  have hBridge15 : (q11EdgeS003G011082P08LogP5 * (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625) (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625 : Int) * 79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 = (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625 : Int) * 79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 := rfl
  have hBridge19 : (q11EdgeS003G011082P08LogP5 * (q11EdgeS003G011082P08LogY ^ 2)) = q11EdgeS003G011082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08LogY ^ 2) 5 q11EdgeS003G011082P08LogP5 q11EdgeS003G011082P08LogP6 q11EdgeS003G011082P08LogP5_exact hBridge19
def q11EdgeS003G011082P08LogPositive : QI := ⟨((156588326125 : Rat) / 549755813888), ((78294163073 : Rat) / 274877906944)⟩
theorem q11EdgeS003G011082P08LogPositive_exact : logPos q11EdgeS003G011082P08LogArgument q11EdgeS003G011082P08LogK = q11EdgeS003G011082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P08LogArgument q11EdgeS003G011082P08LogK q11EdgeS003G011082P08LogDown q11EdgeS003G011082P08LogUp q11EdgeS003G011082P08LogY q11EdgeS003G011082P08LogH0 q11EdgeS003G011082P08LogP6 q11EdgeS003G011082P08LogPositive
    q11EdgeS003G011082P08LogDown_exact q11EdgeS003G011082P08LogUp_exact q11EdgeS003G011082P08LogY_exact q11EdgeS003G011082P08LogH0_exact q11EdgeS003G011082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P08LogDown = N3.frac (1461843941441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082P08LogUp = N3.frac (730921970721) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G011082P08LogY = N3.frac (362332313665) (2561355569217) := rfl
  have hBridge7 : q11EdgeS003G011082P08LogH0 = N3.frac (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588) (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313) := rfl
  have hBridge8 : q11EdgeS003G011082P08LogP6 = N3.frac (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625) (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1461843941441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1461843941440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2561355569217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2561355569216 rfl
  have hInt15 : (0 : Int) * 2561355569217 ≤ (362332313665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362332313665 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G011082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362332313665 : Int) * (44863433429452493181811201407055610538900719952951773909542031967396712910266182716139503739701192754808363778197428758156588 : Int) * (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) = (16255471633449227408768290101031762821879055346287246186810346863312242835692521514546460326910853086609849501447255245096884270402175020 : Int) * 2561355569217 * 44562561615893314957766976457945182040404675353864812152472637467988194351260759688580287790633314872861959624331834153956313 := rfl
  have hBridge21 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0) = N3.frac (16255471633449227408768290101031762821879055346287246186810346863312242835692521514546460326910853086609849501447255245096884270402175020) (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16255471633449227408768290101031762821879055346287246186810346863312242835692521514546460326910853086609849501447255245096884270402175020 : Int) * (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) = (32510943266898454817536580202063525643758110692574492373620693726624485671385043029092920653821706173219699002894510490193768540804350040 : Int) * 1 * 114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) = N3.frac (32510943266898454817536580202063525643758110692574492373620693726624485671385043029092920653821706173219699002894510490193768540804350040) (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (204224730875186743072508720766813266992687218053323069804396450250459857537342986787596711862202176707850832611254782269605371707975686410014690110904921570761537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362332313665 : Int) * (5120175017148015980036777899338025792466506733201736512983844027697893383302627163828613414620979246752185603348373185496953993105712890625 : Int) * (204224730875186743072508720766813266992687218053323069804396450250459857537342986787596711862202176707850832611254782269605371707975686410014690110904921570761537 : Int) = (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * 2561355569217 * 79733065307140364431323225504586757770136010201558843230897857926165589064828919096678855686913363891411607697337418520389408647953003019163751432961 := rfl
  have hBridge31 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) = N3.frac (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625) (204224730875186743072508720766813266992687218053323069804396450250459857537342986787596711862202176707850832611254782269605371707975686410014690110904921570761537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2561355569217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (362332313665 : Int) * (362332313665 : Int) * (6560542351958942077993089 : Int) = (131284705525831945732225 : Int) * 2561355569217 * 2561355569217 := rfl
  have hBridge36 : (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) = N3.frac (131284705525831945732225) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G011082P08LogY ^ 2) = (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogY) := pow_two q11EdgeS003G011082P08LogY
  have hBridge38 : (q11EdgeS003G011082P08LogY ^ 2) = N3.frac (131284705525831945732225) (6560542351958942077993089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6560542351958942077993089 - (131284705525831945732225 : Int) * 1) * (6560542351958942077993089 : Int) = (6429257646433110132260864 : Int) * 1 * 6560542351958942077993089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2)) = N3.frac (6429257646433110132260864) (6560542351958942077993089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (204224730875186743072508720766813266992687218053323069804396450250459857537342986787596711862202176707850832611254782269605371707975686410014690110904921570761537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6560542351958942077993089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200137937098749132134111130093279476416858719558413642815980655198315786270521722908558738333314359065277128386690695281010769569398414019603815087931651744858112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6429257646433110132260864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * 6560542351958942077993089 * (200137937098749132134111130093279476416858719558413642815980655198315786270521722908558738333314359065277128386690695281010769569398414019603815087931651744858112 : Int) = (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * 204224730875186743072508720766813266992687218053323069804396450250459857537342986787596711862202176707850832611254782269605371707975686410014690110904921570761537 * (6429257646433110132260864 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))) = N3.frac (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625) (200137937098749132134111130093279476416858719558413642815980655198315786270521722908558738333314359065277128386690695281010769569398414019603815087931651744858112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (200137937098749132134111130093279476416858719558413642815980655198315786270521722908558738333314359065277128386690695281010769569398414019603815087931651744858112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * (100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 : Int) = (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * 1 * 200137937098749132134111130093279476416858719558413642815980655198315786270521722908558738333314359065277128386690695281010769569398414019603815087931651744858112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2)))) = N3.frac (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625) (100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G011082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G011082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G011082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((730921970721 : Int) * 1099511627776 - (1461843941441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G011082P08LogUp - q11EdgeS003G011082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1461843941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1461843941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1461843941441 : Int) = (1 : Int) * 1099511627776 * (1461843941441 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G011082P08LogUp - q11EdgeS003G011082P08LogDown) / q11EdgeS003G011082P08LogDown) = N3.frac (1) (1461843941441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32510943266898454817536580202063525643758110692574492373620693726624485671385043029092920653821706173219699002894510490193768540804350040 : Int) * 100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 - (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * 114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921) * (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) = (313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965 : Int) * 114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 * 100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) = N3.frac (313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965) (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G011082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965 : Int) * 1 + (0 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) * (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) = (313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogK : Rat) * L2.lo)) = N3.frac (313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965) (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32510943266898454817536580202063525643758110692574492373620693726624485671385043029092920653821706173219699002894510490193768540804350040 : Int) * 100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 + (1855204860332971679811118188058885357297834511661286063945145519321270053218535579142898498048475349523668346556720027314957563132053410589371337890625 : Int) * 114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921) * (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) = (313531845907597145882889331752629274928420371030076385182275745871203069657521704870457663866658122635015765900907929751854201991006900995746886279423571590048715 : Int) * 114140565373444057047596294300685220207283402734026496831663331335836183158409527173739410688583269537102936579446536552700413696665616921 * 100068968549374566067055565046639738208429359779206821407990327599157893135260861454279369166657179532638564193345347640505384784699207009801907543965825872429056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) = N3.frac (313531845907597145882889331752629274928420371030076385182275745871203069657521704870457663866658122635015765900907929751854201991006900995746886279423571590048715) (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1461843941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((313531845907597145882889331752629274928420371030076385182275745871203069657521704870457663866658122635015765900907929751854201991006900995746886279423571590048715 : Int) * 1461843941441 + (1 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) * (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) = (313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 * 1461843941441 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogUp - q11EdgeS003G011082P08LogDown) / q11EdgeS003G011082P08LogDown)) = N3.frac (313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891) (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G011082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891 : Int) * 1 + (0 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) * (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Int) = (313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogUp - q11EdgeS003G011082P08LogDown) / q11EdgeS003G011082P08LogDown)) + ((q11EdgeS003G011082P08LogK : Rat) * L2.hi)) = N3.frac (313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891) (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (313176652250 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 ≤ (313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159797252063012834258569507305008198046759282638952359337419123596126448334628767187942272669255324610697374792825547904966603751397175850136772016610522001571840 rfl
  have hInt114 : (313531845866782638955563954796784674791124893169524025925727452464409868232453763699649881125514355677949308211387226127606361390077834606841711246457402156454965 : Int) * 1099511627776 < ((313176652250 : Int)+1) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940961401980107392479041708208028922245963674932322676150474479994610376153240708809130788163973650248326831333973276140592628880294101257684210967013562595147775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogK : Rat) * L2.lo))) = N3.frac (313176652250) 1099511627776 := root129_rdn_cert (313176652250 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((313176652292 : Int)-1) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 < (313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732642244105645002807551578810177004273331662877818462319875469172452737957318139228071735574641942320165143302733936698255455651281673287342837102170205228892159 rfl
  have hInt118 : (313531845908350139155863502251555330965948282778450156275901971725087651994089761292057154283174270980258048883156290974808623720708251688579422787209851345234891 : Int) * 1099511627776 ≤ (313176652292 : Int) * 1100758654043120226737611215513037120292722957571275035487893603590736824487869475997073060833228974859024206126798824045559232631691277107820982983624084596719616 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368116409937475223930059636702860116019391294693456573168018134418284086530551336769001325258587032538859062824064887347303776980409603820478145881453879367827456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogUp - q11EdgeS003G011082P08LogDown) / q11EdgeS003G011082P08LogDown)) + ((q11EdgeS003G011082P08LogK : Rat) * L2.hi))) = N3.frac (313176652292) 1099511627776 := root129_rup_cert (313176652292 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G011082P08LogPositive.lo = N3.frac (156588326125) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G011082P08LogPositive.hi = N3.frac (78294163073) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (313176652250 : Int) * 549755813888 = (156588326125 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogK : Rat) * L2.lo))) = q11EdgeS003G011082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (313176652292 : Int) * 274877906944 = (78294163073 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P08LogY * q11EdgeS003G011082P08LogP6) / ((1 : Rat) - (q11EdgeS003G011082P08LogY ^ 2))))) + ((q11EdgeS003G011082P08LogUp - q11EdgeS003G011082P08LogDown) / q11EdgeS003G011082P08LogDown)) + ((q11EdgeS003G011082P08LogK : Rat) * L2.hi))) = q11EdgeS003G011082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G011082P08LogValue : QI := ⟨((156588326125 : Rat) / 549755813888), ((78294163073 : Rat) / 274877906944)⟩
theorem q11EdgeS003G011082P08LogValue_exact : logI q11EdgeS003G011082P08LogArgument = q11EdgeS003G011082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P08LogArgument q11EdgeS003G011082P08LogK q11EdgeS003G011082P08LogPositive q11EdgeS003G011082P08LogValue q11EdgeS003G011082P08LogK_exact q11EdgeS003G011082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P08LogArgument = N3.frac (519379575497774870809741025460314384321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (519379575497774870809741025460314384321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519379575497774870809741025460314384320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P08LogPositive.lo = N3.frac (156588326125) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G011082P08LogPositive.hi = N3.frac (78294163073) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G011082P08LogValue.lo = N3.frac (156588326125) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G011082P08LogValue.hi = N3.frac (78294163073) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (156588326125 : Int) * 549755813888 = (156588326125 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G011082P08LogPositive.lo = q11EdgeS003G011082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78294163073 : Int) * 274877906944 = (78294163073 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G011082P08LogPositive.hi = q11EdgeS003G011082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P08AtanMagnitude : Rat := ((22258957962153326111 : Rat) / 4890640646875000000)
def q11EdgeS003G011082P08AtanReduced : Rat := ((4890640646875000000 : Rat) / 22258957962153326111)
def q11EdgeS003G011082P08AtanRatio : Rat := ((-2696395374653326111 : Rat) / 93926472495488304444)
def q11EdgeS003G011082P08AtanDown : Rat := ((-15782121849 : Rat) / 549755813888)
def q11EdgeS003G011082P08AtanUp : Rat := ((-31564243697 : Rat) / 1099511627776)
def q11EdgeS003G011082P08AtanIndex : Nat := 1
theorem q11EdgeS003G011082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P08AtanArgument = q11EdgeS003G011082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P08AtanArgument = N3.frac (22258957962153326111) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (22258957962153326111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22258957962153326111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P08AtanMagnitude = N3.frac (22258957962153326111) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22258957962153326111 : Int) * 4890640646875000000 = (22258957962153326111 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082P08AtanArgument = q11EdgeS003G011082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P08AtanMagnitude = q11EdgeS003G011082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P08AtanMagnitude = N3.frac (22258957962153326111) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (22258957962153326111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17368317315278326110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (22258957962153326111 : Int) = (4890640646875000000 : Int) * 1 * (22258957962153326111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P08AtanMagnitude) = N3.frac (4890640646875000000) (22258957962153326111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P08AtanReduced = N3.frac (4890640646875000000) (22258957962153326111) := rfl
  have hInt14 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 22258957962153326111 = (4890640646875000000 : Int) * 22258957962153326111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P08AtanMagnitude) = q11EdgeS003G011082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P08AtanIndex_exact : atIdx q11EdgeS003G011082P08AtanReduced = q11EdgeS003G011082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P08AtanReduced = N3.frac (4890640646875000000) (22258957962153326111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (22258957962153326111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22258957962153326110 rfl
  have hInt12 : (1 : Int) * 22258957962153326111 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16866167212846673889 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22258957962153326111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22258957962153326110 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4890640646875000000 : Int) * 8 < (3 : Int) * 22258957962153326111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27651748711459978332 rfl
  have hBridge25 : q11EdgeS003G011082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P08AtanIndex]
theorem q11EdgeS003G011082P08AtanRatio_exact : (q11EdgeS003G011082P08AtanReduced - (q11EdgeS003G011082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P08AtanReduced * ((q11EdgeS003G011082P08AtanIndex : Rat) / 4)) = q11EdgeS003G011082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P08AtanReduced = N3.frac (4890640646875000000) (22258957962153326111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89035831848613304444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 4 - (1 : Int) * 22258957962153326111) * (89035831848613304444 : Int) = (-2696395374653326111 : Int) * 22258957962153326111 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P08AtanReduced - ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2696395374653326111) (89035831848613304444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (1 : Int) * (22258957962153326111 : Int) = (1222660161718750000 : Int) * 22258957962153326111 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P08AtanReduced * ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1222660161718750000) (22258957962153326111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 22258957962153326111 + (1222660161718750000 : Int) * 1) * (22258957962153326111 : Int) = (23481618123872076111 : Int) * 1 * 22258957962153326111 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P08AtanReduced * ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23481618123872076111) (22258957962153326111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89035831848613304444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22258957962153326111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93926472495488304444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23481618123872076111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2696395374653326111 : Int) * 22258957962153326111 * (93926472495488304444 : Int) = (-2696395374653326111 : Int) * 89035831848613304444 * (23481618123872076111 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P08AtanReduced - ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P08AtanReduced * ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2696395374653326111) (93926472495488304444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P08AtanRatio = N3.frac (-2696395374653326111) (93926472495488304444) := rfl
  have hInt35 : (93926472495488304444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93926472495488304444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2696395374653326111 : Int) * 93926472495488304444 = (-2696395374653326111 : Int) * 93926472495488304444 := rfl
  have hBridge38 : ((q11EdgeS003G011082P08AtanReduced - ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P08AtanReduced * ((q11EdgeS003G011082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P08AtanDown_exact : rdn q11EdgeS003G011082P08AtanRatio = q11EdgeS003G011082P08AtanDown := by
  have hBridge1 : q11EdgeS003G011082P08AtanRatio = N3.frac (-2696395374653326111) (93926472495488304444) := rfl
  have hInt2 : 0 < (93926472495488304444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-31564243698 : Int) * 93926472495488304444 ≤ (-2696395374653326111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28331082981058734776 rfl
  have hInt4 : (-2696395374653326111 : Int) * 1099511627776 < ((-31564243698 : Int)+1) * 93926472495488304444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65595389514429569667 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P08AtanRatio) = N3.frac (-31564243698) 1099511627776 := root129_rdn_cert (-31564243698 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31564243698 : Int) * 549755813888 = (-15782121849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P08AtanRatio) = q11EdgeS003G011082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P08AtanUp_exact : rup q11EdgeS003G011082P08AtanRatio = q11EdgeS003G011082P08AtanUp := by
  have hBridge1 : q11EdgeS003G011082P08AtanRatio = N3.frac (-2696395374653326111) (93926472495488304444) := rfl
  have hInt2 : 0 < (93926472495488304444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-31564243697 : Int)-1) * 93926472495488304444 < (-2696395374653326111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28331082981058734775 rfl
  have hInt4 : (-2696395374653326111 : Int) * 1099511627776 ≤ (-31564243697 : Int) * 93926472495488304444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65595389514429569668 rfl
  have hBridge5 : (rup q11EdgeS003G011082P08AtanRatio) = N3.frac (-31564243697) 1099511627776 := root129_rup_cert (-31564243697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P08AtanUp = N3.frac (-31564243697) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31564243697 : Int) * 1099511627776 = (-31564243697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P08AtanRatio) = q11EdgeS003G011082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P08AtanH0 : Rat := ((970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G011082P08AtanH1 : Rat := ((3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G011082P08AtanH2 : Rat := ((2124487343643694270444125267162372955131735957965543668718361169538336813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G011082P08AtanH3 : Rat := ((1004138761303285187162178700116227146817925954471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G011082P08AtanH4 : Rat := ((3322304325609720081832775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G011082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P08AtanP1 : Rat := ((249075370056683178801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G011082P08AtanP2 : Rat := ((62038539968873667468483445498986135797601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G011082P08AtanP3 : Rat := ((15452272300523538861578128594231470572185283987005484229856401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G011082P08AtanP4 : Rat := ((3848780441469535549349266522715888450548954541242814406117042149111906160437355201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G011082P08AtanP5 : Rat := ((958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G011082P08AtanP6 : Rat := ((238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G011082P08AtanH6_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 6 0 = q11EdgeS003G011082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P08AtanH5_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 5 1 = q11EdgeS003G011082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-249075370056683178801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH6)) = q11EdgeS003G011082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P08AtanDown ^ 2) 5 0 q11EdgeS003G011082P08AtanH6 q11EdgeS003G011082P08AtanH5 q11EdgeS003G011082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9d1530b258588042 : q11EdgeS003G011082P08AtanH4 = N3.frac (3322304325609720081832775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanH4_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 4 2 = q11EdgeS003G011082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH4 = N3.frac (3322304325609720081832775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d1530b258588042
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-249075370056683178801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-249075370056683178801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH5) = N3.frac (-249075370056683178801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-249075370056683178801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322304325609720081832775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH5)) = N3.frac (3322304325609720081832775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322304325609720081832775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322304325609720081832775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH5)) = q11EdgeS003G011082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P08AtanDown ^ 2) 4 1 q11EdgeS003G011082P08AtanH5 q11EdgeS003G011082P08AtanH4 q11EdgeS003G011082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dab6d9422872df9f : q11EdgeS003G011082P08AtanH3 = N3.frac (1004138761303285187162178700116227146817925954471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanH3_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 3 3 = q11EdgeS003G011082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH3 = N3.frac (1004138761303285187162178700116227146817925954471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dab6d9422872df9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P08AtanH4 = N3.frac (3322304325609720081832775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d1530b258588042
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-249075370056683178801 : Int) * (3322304325609720081832775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-91944908815795586122088910888204170789666975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH4) = N3.frac (-91944908815795586122088910888204170789666975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-91944908815795586122088910888204170789666975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004138761303285187162178700116227146817925954471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH4)) = N3.frac (1004138761303285187162178700116227146817925954471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004138761303285187162178700116227146817925954471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004138761303285187162178700116227146817925954471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH4)) = q11EdgeS003G011082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P08AtanDown ^ 2) 3 2 q11EdgeS003G011082P08AtanH4 q11EdgeS003G011082P08AtanH3 q11EdgeS003G011082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a0eb4b6b5e57a93b : q11EdgeS003G011082P08AtanH2 = N3.frac (2124487343643694270444125267162372955131735957965543668718361169538336813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanH2_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 2 4 = q11EdgeS003G011082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH2 = N3.frac (2124487343643694270444125267162372955131735957965543668718361169538336813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0eb4b6b5e57a93b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P08AtanH3 = N3.frac (1004138761303285187162178700116227146817925954471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dab6d9422872df9f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-249075370056683178801 : Int) * (1004138761303285187162178700116227146817925954471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-250106233559875217155907683790176844641121092587078054339258278369271 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH3) = N3.frac (-250106233559875217155907683790176844641121092587078054339258278369271) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-250106233559875217155907683790176844641121092587078054339258278369271 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124487343643694270444125267162372955131735957965543668718361169538336813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH3)) = N3.frac (2124487343643694270444125267162372955131735957965543668718361169538336813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124487343643694270444125267162372955131735957965543668718361169538336813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124487343643694270444125267162372955131735957965543668718361169538336813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH3)) = q11EdgeS003G011082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P08AtanDown ^ 2) 2 3 q11EdgeS003G011082P08AtanH3 q11EdgeS003G011082P08AtanH2 q11EdgeS003G011082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d9aca87bee21a1f8 : q11EdgeS003G011082P08AtanH1 = N3.frac (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanH1_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 1 5 = q11EdgeS003G011082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH1 = N3.frac (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9aca87bee21a1f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P08AtanH2 = N3.frac (2124487343643694270444125267162372955131735957965543668718361169538336813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0eb4b6b5e57a93b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-249075370056683178801 : Int) * (2124487343643694270444125267162372955131735957965543668718361169538336813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-529157471298792994537967618412580496076037212587751176352065166067530347567232830195439501213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH2) = N3.frac (-529157471298792994537967618412580496076037212587751176352065166067530347567232830195439501213) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-529157471298792994537967618412580496076037212587751176352065166067530347567232830195439501213 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH2)) = N3.frac (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH2)) = q11EdgeS003G011082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P08AtanDown ^ 2) 1 4 q11EdgeS003G011082P08AtanH2 q11EdgeS003G011082P08AtanH1 q11EdgeS003G011082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_341ae6e2d5ecff3c : q11EdgeS003G011082P08AtanH0 = N3.frac (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanH0_exact : hsum (-q11EdgeS003G011082P08AtanDown ^ 2) 0 6 = q11EdgeS003G011082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge8 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (-249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P08AtanH0 = N3.frac (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_341ae6e2d5ecff3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P08AtanH1 = N3.frac (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9aca87bee21a1f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-249075370056683178801 : Int) * (3210736780826534799618274209938815243363495486437671576274111847515682543432089753692384007553321 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-266571817279657609354445042737993142563803852829156791031020212780471067182697568845018334857683891818622609594782707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH1) = N3.frac (-266571817279657609354445042737993142563803852829156791031020212780471067182697568845018334857683891818622609594782707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-266571817279657609354445042737993142563803852829156791031020212780471067182697568845018334857683891818622609594782707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH1)) = N3.frac (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P08AtanDown ^ 2)) * q11EdgeS003G011082P08AtanH1)) = q11EdgeS003G011082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P08AtanDown ^ 2) 0 5 q11EdgeS003G011082P08AtanH1 q11EdgeS003G011082P08AtanH0 q11EdgeS003G011082P08AtanH1_exact hBridge33
theorem q11EdgeS003G011082P08AtanP0_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_131e5928109ea49b : q11EdgeS003G011082P08AtanP1 = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanP1_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP1 = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_131e5928109ea49b
  have hBridge2 : q11EdgeS003G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge10 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (249075370056683178801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08AtanP0 * (q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249075370056683178801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (249075370056683178801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P08AtanP0 * (q11EdgeS003G011082P08AtanDown ^ 2)) = q11EdgeS003G011082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08AtanDown ^ 2) 0 q11EdgeS003G011082P08AtanP0 q11EdgeS003G011082P08AtanP1 q11EdgeS003G011082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06047c42508f839e : q11EdgeS003G011082P08AtanP2 = N3.frac (62038539968873667468483445498986135797601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanP2_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP2 = N3.frac (62038539968873667468483445498986135797601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06047c42508f839e
  have hBridge2 : q11EdgeS003G011082P08AtanP1 = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_131e5928109ea49b
  have hBridge3 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge10 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249075370056683178801 : Int) * (249075370056683178801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (62038539968873667468483445498986135797601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08AtanP1 * (q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (62038539968873667468483445498986135797601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62038539968873667468483445498986135797601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (62038539968873667468483445498986135797601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P08AtanP1 * (q11EdgeS003G011082P08AtanDown ^ 2)) = q11EdgeS003G011082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08AtanDown ^ 2) 1 q11EdgeS003G011082P08AtanP1 q11EdgeS003G011082P08AtanP2 q11EdgeS003G011082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33abdc6ace77226c : q11EdgeS003G011082P08AtanP3 = N3.frac (15452272300523538861578128594231470572185283987005484229856401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanP3_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP3 = N3.frac (15452272300523538861578128594231470572185283987005484229856401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33abdc6ace77226c
  have hBridge2 : q11EdgeS003G011082P08AtanP2 = N3.frac (62038539968873667468483445498986135797601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06047c42508f839e
  have hBridge3 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge10 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62038539968873667468483445498986135797601 : Int) * (249075370056683178801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15452272300523538861578128594231470572185283987005484229856401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08AtanP2 * (q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (15452272300523538861578128594231470572185283987005484229856401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15452272300523538861578128594231470572185283987005484229856401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15452272300523538861578128594231470572185283987005484229856401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P08AtanP2 * (q11EdgeS003G011082P08AtanDown ^ 2)) = q11EdgeS003G011082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08AtanDown ^ 2) 2 q11EdgeS003G011082P08AtanP2 q11EdgeS003G011082P08AtanP3 q11EdgeS003G011082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a6871c7fbbb4255 : q11EdgeS003G011082P08AtanP4 = N3.frac (3848780441469535549349266522715888450548954541242814406117042149111906160437355201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanP4_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP4 = N3.frac (3848780441469535549349266522715888450548954541242814406117042149111906160437355201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a6871c7fbbb4255
  have hBridge2 : q11EdgeS003G011082P08AtanP3 = N3.frac (15452272300523538861578128594231470572185283987005484229856401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33abdc6ace77226c
  have hBridge3 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge10 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15452272300523538861578128594231470572185283987005484229856401 : Int) * (249075370056683178801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3848780441469535549349266522715888450548954541242814406117042149111906160437355201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08AtanP3 * (q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (3848780441469535549349266522715888450548954541242814406117042149111906160437355201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3848780441469535549349266522715888450548954541242814406117042149111906160437355201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3848780441469535549349266522715888450548954541242814406117042149111906160437355201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P08AtanP3 * (q11EdgeS003G011082P08AtanDown ^ 2)) = q11EdgeS003G011082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08AtanDown ^ 2) 3 q11EdgeS003G011082P08AtanP3 q11EdgeS003G011082P08AtanP4 q11EdgeS003G011082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6526777e7b1e5d69 : q11EdgeS003G011082P08AtanP5 = N3.frac (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanP5_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP5 = N3.frac (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6526777e7b1e5d69
  have hBridge2 : q11EdgeS003G011082P08AtanP4 = N3.frac (3848780441469535549349266522715888450548954541242814406117042149111906160437355201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a6871c7fbbb4255
  have hBridge3 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge10 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3848780441469535549349266522715888450548954541242814406117042149111906160437355201 : Int) * (249075370056683178801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08AtanP4 * (q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P08AtanP4 * (q11EdgeS003G011082P08AtanDown ^ 2)) = q11EdgeS003G011082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08AtanDown ^ 2) 4 q11EdgeS003G011082P08AtanP4 q11EdgeS003G011082P08AtanP5 q11EdgeS003G011082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b275fb776c37b022 : q11EdgeS003G011082P08AtanP6 = N3.frac (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanP6_exact : (q11EdgeS003G011082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P08AtanP6 = N3.frac (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b275fb776c37b022
  have hBridge2 : q11EdgeS003G011082P08AtanP5 = N3.frac (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6526777e7b1e5d69
  have hBridge3 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15782121849 : Int) * (-15782121849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (249075370056683178801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P08AtanDown ^ 2) = (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanDown) := pow_two q11EdgeS003G011082P08AtanDown
  have hBridge10 : (q11EdgeS003G011082P08AtanDown ^ 2) = N3.frac (249075370056683178801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (958636412725949020611931217112263554204515788639271494909819914334034126587577088760503367217830294001 : Int) * (249075370056683178801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P08AtanP5 * (q11EdgeS003G011082P08AtanDown ^ 2)) = N3.frac (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P08AtanP5 * (q11EdgeS003G011082P08AtanDown ^ 2)) = q11EdgeS003G011082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P08AtanDown ^ 2) 5 q11EdgeS003G011082P08AtanP5 q11EdgeS003G011082P08AtanP6 q11EdgeS003G011082P08AtanP5_exact hBridge19
def q11EdgeS003G011082P08AtanSeries : QI := ⟨((-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853 : Rat) / (385 * 2 ^ 507)), ((-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS003G011082P08AtanShifted : QI := ⟨((3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291 : Rat) / (36716461181640625 * 2 ^ 507)), ((3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G011082P08AtanPositive : QI := ⟨((20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243 : Rat) / (36716461181640625 * 2 ^ 507)), ((20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G011082P08AtanValue : QI := ⟨((744653757287 : Rat) / 549755813888), ((93081719661 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_7f06f4de75a241a4 : q11EdgeS003G011082P08AtanSeries.lo = N3.frac (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b67eb33c3d598d05 : q11EdgeS003G011082P08AtanSeries.hi = N3.frac (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanSeries_exact : atser q11EdgeS003G011082P08AtanRatio = q11EdgeS003G011082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P08AtanRatio q11EdgeS003G011082P08AtanDown q11EdgeS003G011082P08AtanUp q11EdgeS003G011082P08AtanH0 q11EdgeS003G011082P08AtanP6 q11EdgeS003G011082P08AtanSeries
    q11EdgeS003G011082P08AtanDown_exact q11EdgeS003G011082P08AtanUp_exact q11EdgeS003G011082P08AtanH0_exact q11EdgeS003G011082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P08AtanDown = N3.frac (-15782121849) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G011082P08AtanUp = N3.frac (-31564243697) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P08AtanH0 = N3.frac (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_341ae6e2d5ecff3c
  have hBridge7 : q11EdgeS003G011082P08AtanP6 = N3.frac (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b275fb776c37b022
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-15782121849 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15782121848 rfl
  have hBridge11 : q11EdgeS003G011082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-15782121849 : Int) * (970598860861880310181201103024800651014600971771439449107214929267834113382508571896402502185506637497656691071565163533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-15318109488622792214533631077110606343246958014610666763935500278736874333721631826956001294240154554786290350461591790021417332517 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanH0) = N3.frac (-15318109488622792214533631077110606343246958014610666763935500278736874333721631826956001294240154554786290350461591790021417332517) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P08AtanDown) = N3.frac (15782121849) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15782121849) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15782121849 : Int) * (238772719249527020097748594464544307914492811658978667894183862432473737247334160023544717683609610906278691840133080672801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3768340149413103266800540208407925177765900626636609171597713955318754055729837563911647443383031909470369633773302307553892282129049 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) = N3.frac (3768340149413103266800540208407925177765900626636609171597713955318754055729837563911647443383031909470369633773302307553892282129049) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3768340149413103266800540208407925177765900626636609171597713955318754055729837563911647443383031909470369633773302307553892282129049 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (289872319185623328215426169877532705981992355895123782430593381178365696594602889531665187952540916113105356444100177504145560163773 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) / (13 : Rat)) = N3.frac (289872319185623328215426169877532705981992355895123782430593381178365696594602889531665187952540916113105356444100177504145560163773) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-15318109488622792214533631077110606343246958014610666763935500278736874333721631826956001294240154554786290350461591790021417332517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (289872319185623328215426169877532705981992355895123782430593381178365696594602889531665187952540916113105356444100177504145560163773 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanH0) - (((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) / (13 : Rat))) = N3.frac (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-15318109488622792214533631077110606343246958014610666763935500278736874333721631826956001294240154554786290350461591790021417332517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (289872319185623328215426169877532705981992355895123782430593381178365696594602889531665187952540916113105356444100177504145560163773 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-4629614517119984313156640186006014345170097819589777936024033494300211300684279986829746213518233866201767591014658659872569445620901376092746823628328643 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanH0) + (((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) / (13 : Rat))) = N3.frac (-4629614517119984313156640186006014345170097819589777936024033494300211300684279986829746213518233866201767591014658659872569445620901376092746823628328643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31564243697 : Int) * 549755813888 - (-15782121849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G011082P08AtanUp - q11EdgeS003G011082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-4629614517119984313156640186006014345170097819589777936024033494300211300684279986829746213518233866201767591014658659872569445620901376092746823628328643 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanH0) + (((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P08AtanUp - q11EdgeS003G011082P08AtanDown)) = N3.frac (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P08AtanSeries.lo = N3.frac (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f06f4de75a241a4
  have hBridge53 : q11EdgeS003G011082P08AtanSeries.hi = N3.frac (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b67eb33c3d598d05
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanH0) - (((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) / (13 : Rat))) = q11EdgeS003G011082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P08AtanDown * q11EdgeS003G011082P08AtanH0) + (((-q11EdgeS003G011082P08AtanDown) * q11EdgeS003G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P08AtanUp - q11EdgeS003G011082P08AtanDown)) = q11EdgeS003G011082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a18c4074fa5ff9ba : q11EdgeS003G011082P08AtanShifted.lo = N3.frac (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f64e83f70803335c : q11EdgeS003G011082P08AtanShifted.hi = N3.frac (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanShifted_exact : atanS q11EdgeS003G011082P08AtanReduced = q11EdgeS003G011082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P08AtanReduced q11EdgeS003G011082P08AtanRatio q11EdgeS003G011082P08AtanIndex q11EdgeS003G011082P08AtanSeries q11EdgeS003G011082P08AtanShifted
    q11EdgeS003G011082P08AtanIndex_exact q11EdgeS003G011082P08AtanRatio_exact q11EdgeS003G011082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P08AtanSeries.lo = N3.frac (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f06f4de75a241a4
  have hBridge9 : q11EdgeS003G011082P08AtanSeries.hi = N3.frac (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b67eb33c3d598d05
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-4629614517119984313379841871778944307895975970395478119630167608339456613155836890337087799896078091141149785738115165279660570082858512770938904954433853 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P08AtanSeries.lo) = N3.frac (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-4629614516973271277039494555014569651142953162886505196164900938992499456268292667561483302904669675567069787194281051415325604090780835243561522133831363 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P08AtanSeries.hi) = N3.frac (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P08AtanShifted.lo = N3.frac (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a18c4074fa5ff9ba
  have hBridge21 : q11EdgeS003G011082P08AtanShifted.hi = N3.frac (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f64e83f70803335c
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P08AtanSeries.lo) = q11EdgeS003G011082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P08AtanSeries.hi) = q11EdgeS003G011082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5869d140d80936d4 : q11EdgeS003G011082P08AtanPositive.lo = N3.frac (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf7c1eb81a287d27 : q11EdgeS003G011082P08AtanPositive.hi = N3.frac (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P08AtanPositive_exact : atanP q11EdgeS003G011082P08AtanMagnitude = q11EdgeS003G011082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P08AtanMagnitude q11EdgeS003G011082P08AtanReduced q11EdgeS003G011082P08AtanShifted q11EdgeS003G011082P08AtanPositive
    q11EdgeS003G011082P08AtanReduced_exact q11EdgeS003G011082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P08AtanMagnitude = N3.frac (22258957962153326111) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (22258957962153326111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17368317315278326110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P08AtanShifted.lo = N3.frac (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a18c4074fa5ff9ba
  have hBridge24 : q11EdgeS003G011082P08AtanShifted.hi = N3.frac (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f64e83f70803335c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (3327231637777122455867225087566051454655066328902026293727461967243454254004020949510786304220592097489003371792440923920314884628158994528426018843481496280300520385197 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P08AtanShifted.hi) = N3.frac (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (3327231637763130810372480529701040392084349205486241353398125904868866086571329621460634532297045006986896218963892947656016792970550008806261308262105901727370064254291 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P08AtanShifted.lo) = N3.frac (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P08AtanPositive.lo = N3.frac (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5869d140d80936d4
  have hBridge46 : q11EdgeS003G011082P08AtanPositive.hi = N3.frac (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7c1eb81a287d27
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P08AtanShifted.hi) = q11EdgeS003G011082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P08AtanShifted.lo) = q11EdgeS003G011082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P08AtanValue_exact : atanI q11EdgeS003G011082P08AtanArgument = q11EdgeS003G011082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P08AtanArgument q11EdgeS003G011082P08AtanMagnitude q11EdgeS003G011082P08AtanPositive q11EdgeS003G011082P08AtanValue
    q11EdgeS003G011082P08AtanMagnitude_exact q11EdgeS003G011082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P08AtanArgument = N3.frac (22258957962153326111) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (22258957962153326111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22258957962153326111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P08AtanPositive.lo = N3.frac (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5869d140d80936d4
  have hBridge10 : q11EdgeS003G011082P08AtanPositive.hi = N3.frac (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7c1eb81a287d27
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1489307514574 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4664983079178312830363026006694209788036604014249524507107695507088621915033472637483460276201175055044421083242034076230887239612742560570633224984428649248127417581568 rfl
  have hInt13 : (20837862699058164972740389416333310917775648662930662840019639986165977038339459507354162142147646408586005002020089431325400359199185689682043828723683200717693060732243 : Int) * 1099511627776 < ((1489307514574 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10718993776778896885885485141726513766692487632803453324326229989945210013870332338469408199695713378831206033324257761397880384534790109418764762343571350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P08AtanPositive.lo) = N3.frac (1489307514574) 1099511627776 := root129_rdn_cert (1489307514574 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1489307514576 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4664983220986735958399363230227075556516261798211313040260996485341852824277142592499670464214846158607502108865039147493265733984216596449955565559705489213279923339263 rfl
  have hInt17 : (20837862699072156618312053858478108028927608342088551398122621506775830094929320462889483073715712523967876497228121849759076586439626134592352377425796458620570506799789 : Int) * 1099511627776 ≤ (1489307514576 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10718993634970473757849147918193647998212829848841664791172929011691979104626662383453198011682042275268125007701252690135501890163316073539442421768294510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS003G011082P08AtanPositive.hi) = N3.frac (1489307514576) 1099511627776 := root129_rup_cert (1489307514576 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P08AtanValue.lo = N3.frac (744653757287) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G011082P08AtanValue.hi = N3.frac (93081719661) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1489307514574 : Int) * 549755813888 = (744653757287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P08AtanPositive.lo) = q11EdgeS003G011082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1489307514576 : Int) * 68719476736 = (93081719661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P08AtanPositive.hi) = q11EdgeS003G011082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P08 : EV := ⟨⟨((-693396375103 : Rat) / 1099511627776), ((-346698187539 : Rat) / 549755813888)⟩, ⟨((156588326125 : Rat) / 1099511627776), ((78294163073 : Rat) / 549755813888)⟩, ⟨((744653757287 : Rat) / 549755813888), ((93081719661 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G011082P08AtU_exact : edge q11EdgeS003G011082P08U q11EdgeS003G011082Y = q11EdgeS003G011082P08 := by
  refine q11Edge082_exact q11EdgeS003G011082P08U q11EdgeS003G011082Y q11EdgeS003G011082P08LogArgument q11EdgeS003G011082P08AtanArgument q11EdgeS003G011082P08LogValue q11EdgeS003G011082P08AtanValue q11EdgeS003G011082P08
    q11EdgeS003G011082P08LogArgument_exact q11EdgeS003G011082P08AtanArgument_exact q11EdgeS003G011082P08LogValue_exact q11EdgeS003G011082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P08U = N3.frac (22258957962153326111) (19764773452254445000) := rfl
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
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (22258957962153326111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22258957962153326111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P08LogValue.lo = N3.frac (156588326125) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G011082P08LogValue.hi = N3.frac (78294163073) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (156588326125 : Int) * (1099511627776 : Int) = (156588326125 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) = N3.frac (156588326125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78294163073 : Int) * (549755813888 : Int) = (78294163073 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) = N3.frac (78294163073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P08AtanValue.lo = N3.frac (744653757287) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G011082P08AtanValue.hi = N3.frac (93081719661) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((156588326125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-942923301651 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) - (1 : Rat)) = N3.frac (-942923301651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22258957962153326111 : Int) * (-942923301651 : Int) * (21731598231112155838881464320000 : Int) = (-20988490132984428958075427709261 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) - (1 : Rat))) = N3.frac (-20988490132984428958075427709261) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (744653757287 : Int) * (271644977888901947986018304 : Int) = (91045848330899823125703125 : Int) * 3952954690450889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.lo) = N3.frac (91045848330899823125703125) (271644977888901947986018304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (749365456245246753064878080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20988490132984428958075427709261 : Int) * 271644977888901947986018304 + (91045848330899823125703125 : Int) * 21731598231112155838881464320000) * (749365456245246753064878080000 : Int) = (-472580078155601486483419921009 : Int) * 21731598231112155838881464320000 * 271644977888901947986018304 := rfl
  have hBridge57 : ((q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.lo)) = N3.frac (-472580078155601486483419921009) (749365456245246753064878080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78294163073 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-471461650815 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) - (1 : Rat)) = N3.frac (-471461650815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2173159823111215583888146432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22258957962153326111 : Int) * (-471461650815 : Int) * (2173159823111215583888146432000 : Int) = (-2098849013251699084087020786093 : Int) * 19764773452254445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2098849013251699084087020786093) (2173159823111215583888146432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33955622236112743498252288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (93081719661 : Int) * (33955622236112743498252288 : Int) = (11380731041377761142734375 : Int) * 3952954690450889 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.hi) = N3.frac (11380731041377761142734375) (33955622236112743498252288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2173159823111215583888146432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33955622236112743498252288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2173159823111215583888146432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2098849013251699084087020786093 : Int) * 33955622236112743498252288 + (11380731041377761142734375 : Int) * 2173159823111215583888146432000) * (2173159823111215583888146432000 : Int) = (-1370482226603522370952020786093 : Int) * 2173159823111215583888146432000 * 33955622236112743498252288 := rfl
  have hBridge77 : ((q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.hi)) = N3.frac (-1370482226603522370952020786093) (2173159823111215583888146432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (749365456245246753064878080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-693396375103 : Int) * 749365456245246753064878080000 ≤ (-472580078155601486483419921009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485161333216716670691511894016 rfl
  have hInt80 : (-472580078155601486483419921009 : Int) * 1099511627776 < ((-693396375103 : Int)+1) * 749365456245246753064878080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264204123028530082373366185983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.lo))) = N3.frac (-693396375103) 1099511627776 := root129_rdn_cert (-693396375103 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2173159823111215583888146432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-693396375078 : Int)-1) * 2173159823111215583888146432000 < (-1370482226603522370952020786093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1721959876647899231446034808831 rfl
  have hInt84 : (-1370482226603522370952020786093 : Int) * 1099511627776 ≤ (-693396375078 : Int) * 2173159823111215583888146432000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451199946463316352442111623168 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.hi))) = N3.frac (-693396375078) 1099511627776 := root129_rup_cert (-693396375078 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P08.g.lo = N3.frac (-693396375103) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-693396375103 : Int) * 1099511627776 = (-693396375103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.lo))) = q11EdgeS003G011082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P08.g.hi = N3.frac (-346698187539) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-693396375078 : Int) * 549755813888 = (-346698187539 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P08AtanValue.hi))) = q11EdgeS003G011082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P08.l.lo = N3.frac (156588326125) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (156588326125 : Int) * 1099511627776 = (156588326125 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.lo) = q11EdgeS003G011082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P08.l.hi = N3.frac (78294163073) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78294163073 : Int) * 549755813888 = (78294163073 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P08LogValue.hi) = q11EdgeS003G011082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P08.a.lo = N3.frac (744653757287) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (744653757287 : Int) * 549755813888 = (744653757287 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G011082P08AtanValue.lo = q11EdgeS003G011082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P08.a.hi = N3.frac (93081719661) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (93081719661 : Int) * 68719476736 = (93081719661 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G011082P08AtanValue.hi = q11EdgeS003G011082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P08_exact : edge (q11EdgeS003G011082X - pinnedEdge 8) q11EdgeS003G011082Y = q11EdgeS003G011082P08 := by
  rw [q11EdgeS003G011082P08U_exact]
  exact q11EdgeS003G011082P08AtU_exact

end Li2Lean.P0.Q11Data
end
