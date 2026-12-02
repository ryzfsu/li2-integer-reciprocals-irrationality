/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P04U : Rat := ((7535977260475182299 : Rat) / 5495913327066005000)
def q11EdgeS004G015082P04LogArgument : Rat := ((72489986704074994637060495947282925401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082P04AtanArgument : Rat := ((7535977260475182299 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082P04U_exact : q11EdgeS004G015082X - pinnedEdge 4 = q11EdgeS004G015082P04U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (24 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (7535977260475182299 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 4) = N3.frac (7535977260475182299) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P04U = N3.frac (7535977260475182299) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7535977260475182299 : Int) * 5495913327066005000 = (7535977260475182299 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 4) = q11EdgeS004G015082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P04LogArgument_exact : q11EdgeS004G015082P04U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P04LogArgument := by
  have hBridge1 : q11EdgeS004G015082P04U = N3.frac (7535977260475182299) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7535977260475182299 : Int) * (7535977260475182299 : Int) * (30205063298621724447301626660025000000 : Int) = (56790953270399033599462839697282925401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082P04U * q11EdgeS004G015082P04U) = N3.frac (56790953270399033599462839697282925401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04U ^ 2) = (q11EdgeS004G015082P04U * q11EdgeS004G015082P04U) := pow_two q11EdgeS004G015082P04U
  have hBridge8 : (q11EdgeS004G015082P04U ^ 2) = N3.frac (56790953270399033599462839697282925401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((56790953270399033599462839697282925401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (72489986704074994637060495947282925401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P04U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (72489986704074994637060495947282925401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P04LogArgument = N3.frac (72489986704074994637060495947282925401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72489986704074994637060495947282925401 : Int) * 30205063298621724447301626660025000000 = (72489986704074994637060495947282925401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P04U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P04AtanArgument_exact : q11EdgeS004G015082P04U / q11EdgeS004G015082Y = q11EdgeS004G015082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P04U = N3.frac (7535977260475182299) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7535977260475182299 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (7535977260475182299 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P04U / q11EdgeS004G015082Y) = N3.frac (7535977260475182299) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P04AtanArgument = N3.frac (7535977260475182299) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7535977260475182299 : Int) * 3962200579687500000 = (7535977260475182299 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082P04U / q11EdgeS004G015082Y) = q11EdgeS004G015082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P04LogK : Int := 1
def q11EdgeS004G015082P04LogDown : Rat := ((1319374544765 : Rat) / 1099511627776)
def q11EdgeS004G015082P04LogUp : Rat := ((659687272383 : Rat) / 549755813888)
def q11EdgeS004G015082P04LogY : Rat := ((219862916989 : Rat) / 2418886172541)
theorem q11EdgeS004G015082P04LogK_exact : logRed q11EdgeS004G015082P04LogArgument = q11EdgeS004G015082P04LogK := by
  have hBridge1 : q11EdgeS004G015082P04LogArgument = N3.frac (72489986704074994637060495947282925401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2149736185559701961203029339131765399 : Int) * 72489986704074994637060495947282925401 + (5159212744162747953826390037898893214 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P04LogArgument.num = (72489986704074994637060495947282925401 : Int) ∧ q11EdgeS004G015082P04LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-2149736185559701961203029339131765399) (5159212744162747953826390037898893214) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 72489986704074994637060495947282925401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (72489986704074994637060495947282925401 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 72489986704074994637060495947282925401 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60410126597243448894603253320050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72489986704074994637060495947282925401 : Int) * 1 * (60410126597243448894603253320050000000 : Int) = (72489986704074994637060495947282925401 : Int) * 30205063298621724447301626660025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P04LogArgument / pow2z (1 : Int)) = N3.frac (72489986704074994637060495947282925401) (60410126597243448894603253320050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (60410126597243448894603253320050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60410126597243448894603253320049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (72489986704074994637060495947282925401 : Int) * 3 ≤ (4 : Int) * 60410126597243448894603253320050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24170546276748811667231525438351223797 rfl
  have hBridge42 : (q11EdgeS004G015082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (60410126597243448894603253320050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60410126597243448894603253320049999999 rfl
  have hInt45 : (2 : Int) * 60410126597243448894603253320050000000 ≤ (72489986704074994637060495947282925401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96649706917738086121974981201748776203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 72489986704074994637060495947282925401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G015082P04LogDown_exact : rdn (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK) = q11EdgeS004G015082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogArgument = N3.frac (72489986704074994637060495947282925401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60410126597243448894603253320050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72489986704074994637060495947282925401 : Int) * 1 * (60410126597243448894603253320050000000 : Int) = (72489986704074994637060495947282925401 : Int) * 30205063298621724447301626660025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK) = N3.frac (72489986704074994637060495947282925401) (60410126597243448894603253320050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (60410126597243448894603253320050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1319374544765 : Int) * 60410126597243448894603253320050000000 ≤ (72489986704074994637060495947282925401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24000676577146420353956795026437538176 rfl
  have hInt18 : (72489986704074994637060495947282925401 : Int) * 1099511627776 < ((1319374544765 : Int)+1) * 60410126597243448894603253320050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36409450020097028540646458293612461823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK)) = N3.frac (1319374544765) 1099511627776 := root129_rdn_cert (1319374544765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P04LogDown = N3.frac (1319374544765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1319374544765 : Int) * 1099511627776 = (1319374544765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK)) = q11EdgeS004G015082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P04LogUp_exact : rup (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK) = q11EdgeS004G015082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogArgument = N3.frac (72489986704074994637060495947282925401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60410126597243448894603253320050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72489986704074994637060495947282925401 : Int) * 1 * (60410126597243448894603253320050000000 : Int) = (72489986704074994637060495947282925401 : Int) * 30205063298621724447301626660025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK) = N3.frac (72489986704074994637060495947282925401) (60410126597243448894603253320050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (60410126597243448894603253320050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1319374544766 : Int)-1) * 60410126597243448894603253320050000000 < (72489986704074994637060495947282925401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24000676577146420353956795026437538175 rfl
  have hInt18 : (72489986704074994637060495947282925401 : Int) * 1099511627776 ≤ (1319374544766 : Int) * 60410126597243448894603253320050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36409450020097028540646458293612461824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK)) = N3.frac (1319374544766) 1099511627776 := root129_rup_cert (1319374544766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P04LogUp = N3.frac (659687272383) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1319374544766 : Int) * 549755813888 = (659687272383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P04LogArgument / pow2z q11EdgeS004G015082P04LogK)) = q11EdgeS004G015082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P04LogY_exact : logCoordinate q11EdgeS004G015082P04LogDown = q11EdgeS004G015082P04LogY := by
  have hBridge1 : q11EdgeS004G015082P04LogDown = N3.frac (1319374544765) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1319374544765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (219862916989 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P04LogDown - (1 : Rat)) = N3.frac (219862916989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1319374544765 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2418886172541 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P04LogDown + (1 : Rat)) = N3.frac (2418886172541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219862916989 : Int) * 1099511627776 * (2418886172541 : Int) = (219862916989 : Int) * 1099511627776 * (2418886172541 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P04LogDown - (1 : Rat)) / (q11EdgeS004G015082P04LogDown + (1 : Rat))) = N3.frac (219862916989) (2418886172541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P04LogDown = ((q11EdgeS004G015082P04LogDown - (1 : Rat)) / (q11EdgeS004G015082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P04LogDown = N3.frac (219862916989) (2418886172541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt23 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219862916989 : Int) * 2418886172541 = (219862916989 : Int) * 2418886172541 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P04LogDown = q11EdgeS004G015082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P04LogH0 : Rat := ((882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124 : Rat) / 880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795)
def q11EdgeS004G015082P04LogH1 : Rat := ((50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449 : Rat) / 150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195)
def q11EdgeS004G015082P04LogH2 : Rat := ((5171706834215601829164483895139176839798825845635615009213136184489997231904 : Rat) / 25705855752903178424467218291060264919648380546103125738348943114638162452595)
def q11EdgeS004G015082P04LogH3 : Rat := ((126337905295157547726203766864595164093265609285837 : Rat) / 878680924006665279825686485937044168355191075271199)
def q11EdgeS004G015082P04LogH4 : Rat := ((2399858177526397769992540 : Rat) / 21453704490936844215454497)
def q11EdgeS004G015082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P04LogP1 : Rat := ((48339702266911904826121 : Rat) / 5851010315710048422396681)
def q11EdgeS004G015082P04LogP2 : Rat := ((2336726815253687950336066849792274771243906641 : Rat) / 34234321714545400512689083867677045520332119815761)
def q11EdgeS004G015082P04LogP3 : Rat := ((112956678528472535237873458561286310312968562042880378242341862169561 : Rat) / 200305369503141650060783519151118947425831536722881499259861894399777889241)
def q11EdgeS004G015082P04LogP4 : Rat := ((5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881 : Rat) / 1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121)
def q11EdgeS004G015082P04LogP5 : Rat := ((263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601 : Rat) / 6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401)
def q11EdgeS004G015082P04LogP6 : Rat := ((12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721 : Rat) / 40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081)
theorem q11EdgeS004G015082P04LogH6_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 6 0 = q11EdgeS004G015082P04LogH6 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P04LogH5_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 5 1 = q11EdgeS004G015082P04LogH5 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48339702266911904826121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5851010315710048422396681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH6)) = q11EdgeS004G015082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 5 0 q11EdgeS004G015082P04LogH6 q11EdgeS004G015082P04LogH5 q11EdgeS004G015082P04LogH6_exact hBridge32
theorem q11EdgeS004G015082P04LogH4_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 4 2 = q11EdgeS004G015082P04LogH4 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH4 = N3.frac (2399858177526397769992540) (21453704490936844215454497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64361113472810532646363491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48339702266911904826121 : Int) * (1 : Int) * (64361113472810532646363491 : Int) = (48339702266911904826121 : Int) * 5851010315710048422396681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH5) = N3.frac (48339702266911904826121) (64361113472810532646363491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64361113472810532646363491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21453704490936844215454497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64361113472810532646363491 + (48339702266911904826121 : Int) * 9) * (21453704490936844215454497 : Int) = (2399858177526397769992540 : Int) * 9 * 64361113472810532646363491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH5)) = N3.frac (2399858177526397769992540) (21453704490936844215454497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21453704490936844215454497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21453704490936844215454497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2399858177526397769992540 : Int) * 21453704490936844215454497 = (2399858177526397769992540 : Int) * 21453704490936844215454497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH5)) = q11EdgeS004G015082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 4 1 q11EdgeS004G015082P04LogH5 q11EdgeS004G015082P04LogH4 q11EdgeS004G015082P04LogH5_exact hBridge32
theorem q11EdgeS004G015082P04LogH3_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 3 3 = q11EdgeS004G015082P04LogH3 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH3 = N3.frac (126337905295157547726203766864595164093265609285837) (878680924006665279825686485937044168355191075271199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P04LogH4 = N3.frac (2399858177526397769992540) (21453704490936844215454497) := rfl
  have hInt19 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21453704490936844215454497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125525846286666468546526640848149166907884439324457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48339702266911904826121 : Int) * (2399858177526397769992540 : Int) * (125525846286666468546526640848149166907884439324457 : Int) = (116008429784439882811018002349428169340167137340 : Int) * 5851010315710048422396681 * 21453704490936844215454497 := rfl
  have hBridge23 : ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH4) = N3.frac (116008429784439882811018002349428169340167137340) (125525846286666468546526640848149166907884439324457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125525846286666468546526640848149166907884439324457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (878680924006665279825686485937044168355191075271199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125525846286666468546526640848149166907884439324457 + (116008429784439882811018002349428169340167137340 : Int) * 7) * (878680924006665279825686485937044168355191075271199 : Int) = (126337905295157547726203766864595164093265609285837 : Int) * 7 * 125525846286666468546526640848149166907884439324457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH4)) = N3.frac (126337905295157547726203766864595164093265609285837) (878680924006665279825686485937044168355191075271199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (878680924006665279825686485937044168355191075271199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (878680924006665279825686485937044168355191075271199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126337905295157547726203766864595164093265609285837 : Int) * 878680924006665279825686485937044168355191075271199 = (126337905295157547726203766864595164093265609285837 : Int) * 878680924006665279825686485937044168355191075271199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH4)) = q11EdgeS004G015082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 3 2 q11EdgeS004G015082P04LogH4 q11EdgeS004G015082P04LogH3 q11EdgeS004G015082P04LogH4_exact hBridge32
theorem q11EdgeS004G015082P04LogH2_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 2 4 = q11EdgeS004G015082P04LogH2 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH2 = N3.frac (5171706834215601829164483895139176839798825845635615009213136184489997231904) (25705855752903178424467218291060264919648380546103125738348943114638162452595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P04LogH3 = N3.frac (126337905295157547726203766864595164093265609285837) (878680924006665279825686485937044168355191075271199) := rfl
  have hInt19 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (878680924006665279825686485937044168355191075271199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5141171150580635684893443658212052983929676109220625147669788622927632490519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48339702266911904826121 : Int) * (126337905295157547726203766864595164093265609285837 : Int) * (5141171150580635684893443658212052983929676109220625147669788622927632490519 : Int) = (6107136726993228854208047385424771173829947282997972308669512312472948277 : Int) * 5851010315710048422396681 * 878680924006665279825686485937044168355191075271199 := rfl
  have hBridge23 : ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH3) = N3.frac (6107136726993228854208047385424771173829947282997972308669512312472948277) (5141171150580635684893443658212052983929676109220625147669788622927632490519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5141171150580635684893443658212052983929676109220625147669788622927632490519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25705855752903178424467218291060264919648380546103125738348943114638162452595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5141171150580635684893443658212052983929676109220625147669788622927632490519 + (6107136726993228854208047385424771173829947282997972308669512312472948277 : Int) * 5) * (25705855752903178424467218291060264919648380546103125738348943114638162452595 : Int) = (5171706834215601829164483895139176839798825845635615009213136184489997231904 : Int) * 5 * 5141171150580635684893443658212052983929676109220625147669788622927632490519 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH3)) = N3.frac (5171706834215601829164483895139176839798825845635615009213136184489997231904) (25705855752903178424467218291060264919648380546103125738348943114638162452595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25705855752903178424467218291060264919648380546103125738348943114638162452595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25705855752903178424467218291060264919648380546103125738348943114638162452595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5171706834215601829164483895139176839798825845635615009213136184489997231904 : Int) * 25705855752903178424467218291060264919648380546103125738348943114638162452595 = (5171706834215601829164483895139176839798825845635615009213136184489997231904 : Int) * 25705855752903178424467218291060264919648380546103125738348943114638162452595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH3)) = q11EdgeS004G015082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 2 3 q11EdgeS004G015082P04LogH3 q11EdgeS004G015082P04LogH2 q11EdgeS004G015082P04LogH3_exact hBridge32
theorem q11EdgeS004G015082P04LogH1_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 1 5 = q11EdgeS004G015082P04LogH1 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH1 = N3.frac (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449) (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P04LogH2 = N3.frac (5171706834215601829164483895139176839798825845635615009213136184489997231904) (25705855752903178424467218291060264919648380546103125738348943114638162452595) := rfl
  have hInt19 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25705855752903178424467218291060264919648380546103125738348943114638162452595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48339702266911904826121 : Int) * (5171706834215601829164483895139176839798825845635615009213136184489997231904 : Int) * (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) = (249998768577735718495220312792029381301303616567603123626548156386059116010749960597287188433764384 : Int) * 5851010315710048422396681 * 25705855752903178424467218291060264919648380546103125738348943114638162452595 := rfl
  have hBridge23 : ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH2) = N3.frac (249998768577735718495220312792029381301303616567603123626548156386059116010749960597287188433764384) (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 + (249998768577735718495220312792029381301303616567603123626548156386059116010749960597287188433764384 : Int) * 3) * (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) = (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449 : Int) * 3 * 150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH2)) = N3.frac (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449) (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449 : Int) * 150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 = (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449 : Int) * 150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH2)) = q11EdgeS004G015082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 1 4 q11EdgeS004G015082P04LogH2 q11EdgeS004G015082P04LogH1 q11EdgeS004G015082P04LogH2_exact hBridge32
theorem q11EdgeS004G015082P04LogH0_exact : hsum (q11EdgeS004G015082P04LogY ^ 2) 0 6 = q11EdgeS004G015082P04LogH0 := by
  have hBridge1 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt2 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge6 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge8 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P04LogH0 = N3.frac (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124) (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P04LogH1 = N3.frac (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449) (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195) := rfl
  have hInt19 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48339702266911904826121 : Int) * (50385074496708065879011450621240383578097396676670632489969454541815093105247294284439790680083043449 : Int) * (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) = (2435599499867044094310141301837819027682994103516084493051471760363715736653278714213776957925733760915816519508200833131329 : Int) * 5851010315710048422396681 * 150405227184390990481548690925345062590388279180309088099028719156287101967709632971527510474947837195 := rfl
  have hBridge23 : ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH1) = N3.frac (2435599499867044094310141301837819027682994103516084493051471760363715736653278714213776957925733760915816519508200833131329) (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 + (2435599499867044094310141301837819027682994103516084493051471760363715736653278714213776957925733760915816519508200833131329 : Int) * 1) * (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) = (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124 : Int) * 1 * 880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH1)) = N3.frac (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124) (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124 : Int) * 880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 = (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124 : Int) * 880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P04LogY ^ 2) * q11EdgeS004G015082P04LogH1)) = q11EdgeS004G015082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 0 5 q11EdgeS004G015082P04LogH1 q11EdgeS004G015082P04LogH0 q11EdgeS004G015082P04LogH1_exact hBridge32
theorem q11EdgeS004G015082P04LogP0_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P04LogP0 := by
  have hBridge1 : q11EdgeS004G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P04LogP1_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P04LogP1 := by
  have hBridge1 : q11EdgeS004G015082P04LogP1 = N3.frac (48339702266911904826121) (5851010315710048422396681) := rfl
  have hBridge2 : q11EdgeS004G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt4 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge8 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge10 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (48339702266911904826121 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 1 * 5851010315710048422396681 := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogP0 * (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48339702266911904826121 : Int) * 5851010315710048422396681 = (48339702266911904826121 : Int) * 5851010315710048422396681 := rfl
  have hBridge19 : (q11EdgeS004G015082P04LogP0 * (q11EdgeS004G015082P04LogY ^ 2)) = q11EdgeS004G015082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 0 q11EdgeS004G015082P04LogP0 q11EdgeS004G015082P04LogP1 q11EdgeS004G015082P04LogP0_exact hBridge19
theorem q11EdgeS004G015082P04LogP2_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P04LogP2 := by
  have hBridge1 : q11EdgeS004G015082P04LogP2 = N3.frac (2336726815253687950336066849792274771243906641) (34234321714545400512689083867677045520332119815761) := rfl
  have hBridge2 : q11EdgeS004G015082P04LogP1 = N3.frac (48339702266911904826121) (5851010315710048422396681) := rfl
  have hBridge3 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt4 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge8 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge10 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge9.trans hBridge8
  have hInt11 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34234321714545400512689083867677045520332119815761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48339702266911904826121 : Int) * (48339702266911904826121 : Int) * (34234321714545400512689083867677045520332119815761 : Int) = (2336726815253687950336066849792274771243906641 : Int) * 5851010315710048422396681 * 5851010315710048422396681 := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogP1 * (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (2336726815253687950336066849792274771243906641) (34234321714545400512689083867677045520332119815761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34234321714545400512689083867677045520332119815761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34234321714545400512689083867677045520332119815761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2336726815253687950336066849792274771243906641 : Int) * 34234321714545400512689083867677045520332119815761 = (2336726815253687950336066849792274771243906641 : Int) * 34234321714545400512689083867677045520332119815761 := rfl
  have hBridge19 : (q11EdgeS004G015082P04LogP1 * (q11EdgeS004G015082P04LogY ^ 2)) = q11EdgeS004G015082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 1 q11EdgeS004G015082P04LogP1 q11EdgeS004G015082P04LogP2 q11EdgeS004G015082P04LogP1_exact hBridge19
theorem q11EdgeS004G015082P04LogP3_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P04LogP3 := by
  have hBridge1 : q11EdgeS004G015082P04LogP3 = N3.frac (112956678528472535237873458561286310312968562042880378242341862169561) (200305369503141650060783519151118947425831536722881499259861894399777889241) := rfl
  have hBridge2 : q11EdgeS004G015082P04LogP2 = N3.frac (2336726815253687950336066849792274771243906641) (34234321714545400512689083867677045520332119815761) := rfl
  have hBridge3 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt4 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge8 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge10 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge9.trans hBridge8
  have hInt11 : (34234321714545400512689083867677045520332119815761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (200305369503141650060783519151118947425831536722881499259861894399777889241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2336726815253687950336066849792274771243906641 : Int) * (48339702266911904826121 : Int) * (200305369503141650060783519151118947425831536722881499259861894399777889241 : Int) = (112956678528472535237873458561286310312968562042880378242341862169561 : Int) * 34234321714545400512689083867677045520332119815761 * 5851010315710048422396681 := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogP2 * (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (112956678528472535237873458561286310312968562042880378242341862169561) (200305369503141650060783519151118947425831536722881499259861894399777889241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (200305369503141650060783519151118947425831536722881499259861894399777889241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (200305369503141650060783519151118947425831536722881499259861894399777889241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112956678528472535237873458561286310312968562042880378242341862169561 : Int) * 200305369503141650060783519151118947425831536722881499259861894399777889241 = (112956678528472535237873458561286310312968562042880378242341862169561 : Int) * 200305369503141650060783519151118947425831536722881499259861894399777889241 := rfl
  have hBridge19 : (q11EdgeS004G015082P04LogP2 * (q11EdgeS004G015082P04LogY ^ 2)) = q11EdgeS004G015082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 2 q11EdgeS004G015082P04LogP2 q11EdgeS004G015082P04LogP3 q11EdgeS004G015082P04LogP2_exact hBridge19
theorem q11EdgeS004G015082P04LogP4_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P04LogP4 := by
  have hBridge1 : q11EdgeS004G015082P04LogP4 = N3.frac (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881) (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121) := rfl
  have hBridge2 : q11EdgeS004G015082P04LogP3 = N3.frac (112956678528472535237873458561286310312968562042880378242341862169561) (200305369503141650060783519151118947425831536722881499259861894399777889241) := rfl
  have hBridge3 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt4 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge8 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge10 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge9.trans hBridge8
  have hInt11 : (200305369503141650060783519151118947425831536722881499259861894399777889241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112956678528472535237873458561286310312968562042880378242341862169561 : Int) * (48339702266911904826121 : Int) * (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 : Int) = (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881 : Int) * 200305369503141650060783519151118947425831536722881499259861894399777889241 * 5851010315710048422396681 := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogP3 * (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881) (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881 : Int) * 1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 = (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881 : Int) * 1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 := rfl
  have hBridge19 : (q11EdgeS004G015082P04LogP3 * (q11EdgeS004G015082P04LogY ^ 2)) = q11EdgeS004G015082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 3 q11EdgeS004G015082P04LogP3 q11EdgeS004G015082P04LogP4 q11EdgeS004G015082P04LogP3_exact hBridge19
theorem q11EdgeS004G015082P04LogP5_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P04LogP5 := by
  have hBridge1 : q11EdgeS004G015082P04LogP5 = N3.frac (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601) (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401) := rfl
  have hBridge2 : q11EdgeS004G015082P04LogP4 = N3.frac (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881) (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121) := rfl
  have hBridge3 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt4 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge8 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge10 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge9.trans hBridge8
  have hInt11 : (1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5460292209125643097449708915230085996113716259399031454949322243731673015346798871523902881 : Int) * (48339702266911904826121 : Int) * (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 : Int) = (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601 : Int) * 1171988783254994731025054734483208279925103474132278608563860149269769625722412724453461120584009121 * 5851010315710048422396681 := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogP4 * (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601) (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601 : Int) * 6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 = (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601 : Int) * 6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 := rfl
  have hBridge19 : (q11EdgeS004G015082P04LogP4 * (q11EdgeS004G015082P04LogY ^ 2)) = q11EdgeS004G015082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 4 q11EdgeS004G015082P04LogP4 q11EdgeS004G015082P04LogP5 q11EdgeS004G015082P04LogP4_exact hBridge19
theorem q11EdgeS004G015082P04LogP6_exact : (q11EdgeS004G015082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P04LogP6 := by
  have hBridge1 : q11EdgeS004G015082P04LogP6 = N3.frac (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721) (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081) := rfl
  have hBridge2 : q11EdgeS004G015082P04LogP5 = N3.frac (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601) (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401) := rfl
  have hBridge3 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hInt4 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge8 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge10 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge9.trans hBridge8
  have hInt11 : (6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263948899679472262334029523408810370604598032157146360128289433691361529701467635048890501359290592020993595954601 : Int) * (48339702266911904826121 : Int) * (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 : Int) = (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721 : Int) * 6857318460721442233115060489813866961716368616377985356844305286092252793716931160384665003920589474083033920574042384127401 * 5851010315710048422396681 := rfl
  have hBridge15 : (q11EdgeS004G015082P04LogP5 * (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721) (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721 : Int) * 40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 = (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721 : Int) * 40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 := rfl
  have hBridge19 : (q11EdgeS004G015082P04LogP5 * (q11EdgeS004G015082P04LogY ^ 2)) = q11EdgeS004G015082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04LogY ^ 2) 5 q11EdgeS004G015082P04LogP5 q11EdgeS004G015082P04LogP6 q11EdgeS004G015082P04LogP5_exact hBridge19
def q11EdgeS004G015082P04LogPositive : QI := ⟨((120319401939 : Rat) / 137438953472), ((481277607757 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082P04LogPositive_exact : logPos q11EdgeS004G015082P04LogArgument q11EdgeS004G015082P04LogK = q11EdgeS004G015082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P04LogArgument q11EdgeS004G015082P04LogK q11EdgeS004G015082P04LogDown q11EdgeS004G015082P04LogUp q11EdgeS004G015082P04LogY q11EdgeS004G015082P04LogH0 q11EdgeS004G015082P04LogP6 q11EdgeS004G015082P04LogPositive
    q11EdgeS004G015082P04LogDown_exact q11EdgeS004G015082P04LogUp_exact q11EdgeS004G015082P04LogY_exact q11EdgeS004G015082P04LogH0_exact q11EdgeS004G015082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P04LogDown = N3.frac (1319374544765) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P04LogUp = N3.frac (659687272383) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G015082P04LogY = N3.frac (219862916989) (2418886172541) := rfl
  have hBridge7 : q11EdgeS004G015082P04LogH0 = N3.frac (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124) (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795) := rfl
  have hBridge8 : q11EdgeS004G015082P04LogP6 = N3.frac (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721) (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1319374544765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319374544764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2418886172541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2418886172540 rfl
  have hInt15 : (0 : Int) * 2418886172541 ≤ (219862916989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219862916989 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219862916989 : Int) * (882458135292452130677409570827950745781283633205357538621403983475536157596992777630245785794401382934905169659843640129481124 : Int) * (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) = (194019819746072134045383480808499850820691005397293848503983105517515733930015644784151265337781546677163856507509163616507697577654415636 : Int) * 2418886172541 * 880022535792585086583099429526112926753600639101841454128352511715172441860339498916032008836475649173989353140335439296349795 := rfl
  have hBridge21 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0) = N3.frac (194019819746072134045383480808499850820691005397293848503983105517515733930015644784151265337781546677163856507509163616507697577654415636) (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (194019819746072134045383480808499850820691005397293848503983105517515733930015644784151265337781546677163856507509163616507697577654415636 : Int) * (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) = (388039639492144268090766961616999701641382010794587697007966211035031467860031289568302530675563093354327713015018327233015395155308831272 : Int) * 1 * 2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) = N3.frac (388039639492144268090766961616999701641382010794587697007966211035031467860031289568302530675563093354327713015018327233015395155308831272) (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (97051134091531962921634564314000533038356337918113793564986190784704466074468001796156804641779080484655451287023729535340347170143394448326197980256068995771821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219862916989 : Int) * (12759211224184688268699471827652526406444779005291596310944486106594501505218743936420678610121343089245718051402929707926500953914932721 : Int) * (97051134091531962921634564314000533038356337918113793564986190784704466074468001796156804641779080484655451287023729535340347170143394448326197980256068995771821 : Int) = (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * 2418886172541 * 40122241051790109002539750491254835294741381498814366769685108755214638615039749917351753721337070722405244303576304196221419632799325633989263556081 := rfl
  have hBridge31 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) = N3.frac (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069) (97051134091531962921634564314000533038356337918113793564986190784704466074468001796156804641779080484655451287023729535340347170143394448326197980256068995771821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2418886172541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (219862916989 : Int) * (219862916989 : Int) * (5851010315710048422396681 : Int) = (48339702266911904826121 : Int) * 2418886172541 * 2418886172541 := rfl
  have hBridge36 : (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) = N3.frac (48339702266911904826121) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082P04LogY ^ 2) = (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogY) := pow_two q11EdgeS004G015082P04LogY
  have hBridge38 : (q11EdgeS004G015082P04LogY ^ 2) = N3.frac (48339702266911904826121) (5851010315710048422396681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5851010315710048422396681 - (48339702266911904826121 : Int) * 1) * (5851010315710048422396681 : Int) = (5802670613443136517570560 : Int) * 1 * 5851010315710048422396681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2)) = N3.frac (5802670613443136517570560) (5851010315710048422396681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (97051134091531962921634564314000533038356337918113793564986190784704466074468001796156804641779080484655451287023729535340347170143394448326197980256068995771821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5851010315710048422396681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (96249319930641789888839703360394273451661408990457415030333448470358581123471625881511605625087515042436052615395818465255962375139396479499526200135164845096960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5802670613443136517570560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * 5851010315710048422396681 * (96249319930641789888839703360394273451661408990457415030333448470358581123471625881511605625087515042436052615395818465255962375139396479499526200135164845096960 : Int) = (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * 97051134091531962921634564314000533038356337918113793564986190784704466074468001796156804641779080484655451287023729535340347170143394448326197980256068995771821 * (5802670613443136517570560 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))) = N3.frac (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069) (96249319930641789888839703360394273451661408990457415030333448470358581123471625881511605625087515042436052615395818465255962375139396479499526200135164845096960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (96249319930641789888839703360394273451661408990457415030333448470358581123471625881511605625087515042436052615395818465255962375139396479499526200135164845096960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * (48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 : Int) = (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * 1 * 96249319930641789888839703360394273451661408990457415030333448470358581123471625881511605625087515042436052615395818465255962375139396479499526200135164845096960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2)))) = N3.frac (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069) (48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G015082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G015082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G015082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((659687272383 : Int) * 1099511627776 - (1319374544765 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G015082P04LogUp - q11EdgeS004G015082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1319374544765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1319374544765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1319374544765 : Int) = (1 : Int) * 1099511627776 * (1319374544765 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082P04LogUp - q11EdgeS004G015082P04LogDown) / q11EdgeS004G015082P04LogDown) = N3.frac (1) (1319374544765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((388039639492144268090766961616999701641382010794587697007966211035031467860031289568302530675563093354327713015018327233015395155308831272 : Int) * 48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 - (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * 2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095) * (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) = (675499863879424290639507867692123307046903746654401014776464070805794609513541879974732262048021672376805426366817617427574547910962877804514516174618164715291383 : Int) * 2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 * 48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) = N3.frac (675499863879424290639507867692123307046903746654401014776464070805794609513541879974732262048021672376805426366817617427574547910962877804514516174618164715291383) (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((675499863879424290639507867692123307046903746654401014776464070805794609513541879974732262048021672376805426366817617427574547910962877804514516174618164715291383 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960) * (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 : Int) = (309374354972627623431313372505118520119382249093604654285802907483407165819484249920482436046618453567877057262126575274779569972924787090480730980018688778062627619156107758407 : Int) * 3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogK : Rat) * L2.lo)) = N3.frac (309374354972627623431313372505118520119382249093604654285802907483407165819484249920482436046618453567877057262126575274779569972924787090480730980018688778062627619156107758407) (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((388039639492144268090766961616999701641382010794587697007966211035031467860031289568302530675563093354327713015018327233015395155308831272 : Int) * 48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 + (2805277398228035186025914101431311528036298921052876231452486181041450689925744248380106755040156750848020126559301169365246294543828167404742897069 : Int) * 2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095) * (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) = (675499863879856303358834985110771297818524168629718604810306213745438292385422263380980826662272208817081610506448212527064680291045125733874265712398495121440009 : Int) * 2128674343353151317933070470823259862808360530507504738881540430412737331049357460199842484197506073782219394589510409604407401859859979095 * 48124659965320894944419851680197136725830704495228707515166724235179290561735812940755802812543757521218026307697909232627981187569698239749763100067582422548480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) = N3.frac (675499863879856303358834985110771297818524168629718604810306213745438292385422263380980826662272208817081610506448212527064680291045125733874265712398495121440009) (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1319374544765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((675499863879856303358834985110771297818524168629718604810306213745438292385422263380980826662272208817081610506448212527064680291045125733874265712398495121440009 : Int) * 1319374544765 + (1 : Int) * 3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960) * (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) = (675499863882664905989553262708691093834360090029589485125874426676836304012960020755044027630988070349952169858764934291229964096403971917845622850938712059051273 : Int) * 3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 * 1319374544765 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogUp - q11EdgeS004G015082P04LogDown) / q11EdgeS004G015082P04LogDown)) = N3.frac (675499863882664905989553262708691093834360090029589485125874426676836304012960020755044027630988070349952169858764934291229964096403971917845622850938712059051273) (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((675499863882664905989553262708691093834360090029589485125874426676836304012960020755044027630988070349952169858764934291229964096403971917845622850938712059051273 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960) * (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 : Int) = (309374354972936672594535780211750895426291492863685568771476747063673575214519610118162010150567052007054087854903177656751807007830586300480145541077058806388721460585360749753 : Int) * 3705598817329708910720328579375179527888964246132610478667837766108805373253657596438196816565869329133788025692739010912354551442866764460731758705203846536232960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogUp - q11EdgeS004G015082P04LogDown) / q11EdgeS004G015082P04LogDown)) + ((q11EdgeS004G015082P04LogK : Rat) * L2.hi)) = N3.frac (309374354972936672594535780211750895426291492863685568771476747063673575214519610118162010150567052007054087854903177656751807007830586300480145541077058806388721460585360749753) (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (962555215512 : Int) * 353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 ≤ (309374354972627623431313372505118520119382249093604654285802907483407165819484249920482436046618453567877057262126575274779569972924787090480730980018688778062627619156107758407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222761262513948334960825777339860150985567539781239866462896566378387297379134636402988427004210647628552598225890269899144185854394263871749437092051884058067440898543118712832 rfl
  have hInt114 : (309374354972627623431313372505118520119382249093604654285802907483407165819484249920482436046618453567877057262126575274779569972924787090480730980018688778062627619156107758407 : Int) * 1099511627776 < ((962555215512 : Int)+1) * 353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130632179385323526184225089681240801915220218677146600390039011596771906460516242163581551382274388185140260059321198884458962743596417248239172098431576037932559101456881287167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogK : Rat) * L2.lo))) = N3.frac (962555215512) 1099511627776 := root129_rdn_cert (962555215512 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((962555215514 : Int)-1) * 353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 < (309374354972936672594535780211750895426291492863685568771476747063673575214519610118162010150567052007054087854903177656751807007830586300480145541077058806388721460585360749753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209170969132156684853064955239889395227633154696754588728577390073376397568633418935358547511035448708812012469692060604928057465074742788085799095723092087674223757100819939327 rfl
  have hInt118 : (309374354972936672594535780211750895426291492863685568771476747063673575214519610118162010150567052007054087854903177656751807007830586300480145541077058806388721460585360749753 : Int) * 1099511627776 ≤ (962555215514 : Int) * 353393441899271861145050867021100952900787758458386466852935577975159203839650878566569978386485035813692858285211468783603148597990681119988609190483460096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144222472767115176291985911781211557673154603761631878124358187901782806271017459631211430875449587104880845815519408178675091132915938331902810094760368008325776242899180060672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogUp - q11EdgeS004G015082P04LogDown) / q11EdgeS004G015082P04LogDown)) + ((q11EdgeS004G015082P04LogK : Rat) * L2.hi))) = N3.frac (962555215514) 1099511627776 := root129_rup_cert (962555215514 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082P04LogPositive.lo = N3.frac (120319401939) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G015082P04LogPositive.hi = N3.frac (481277607757) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (962555215512 : Int) * 137438953472 = (120319401939 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogK : Rat) * L2.lo))) = q11EdgeS004G015082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (962555215514 : Int) * 549755813888 = (481277607757 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P04LogY * q11EdgeS004G015082P04LogP6) / ((1 : Rat) - (q11EdgeS004G015082P04LogY ^ 2))))) + ((q11EdgeS004G015082P04LogUp - q11EdgeS004G015082P04LogDown) / q11EdgeS004G015082P04LogDown)) + ((q11EdgeS004G015082P04LogK : Rat) * L2.hi))) = q11EdgeS004G015082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082P04LogValue : QI := ⟨((120319401939 : Rat) / 137438953472), ((481277607757 : Rat) / 549755813888)⟩
theorem q11EdgeS004G015082P04LogValue_exact : logI q11EdgeS004G015082P04LogArgument = q11EdgeS004G015082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P04LogArgument q11EdgeS004G015082P04LogK q11EdgeS004G015082P04LogPositive q11EdgeS004G015082P04LogValue q11EdgeS004G015082P04LogK_exact q11EdgeS004G015082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P04LogArgument = N3.frac (72489986704074994637060495947282925401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (72489986704074994637060495947282925401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72489986704074994637060495947282925400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P04LogPositive.lo = N3.frac (120319401939) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G015082P04LogPositive.hi = N3.frac (481277607757) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G015082P04LogValue.lo = N3.frac (120319401939) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G015082P04LogValue.hi = N3.frac (481277607757) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120319401939 : Int) * 137438953472 = (120319401939 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G015082P04LogPositive.lo = q11EdgeS004G015082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481277607757 : Int) * 549755813888 = (481277607757 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G015082P04LogPositive.hi = q11EdgeS004G015082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P04AtanMagnitude : Rat := ((7535977260475182299 : Rat) / 3962200579687500000)
def q11EdgeS004G015082P04AtanReduced : Rat := ((3962200579687500000 : Rat) / 7535977260475182299)
def q11EdgeS004G015082P04AtanRatio : Rat := ((388423898899817701 : Rat) / 19034155100637864598)
def q11EdgeS004G015082P04AtanDown : Rat := ((22437381175 : Rat) / 1099511627776)
def q11EdgeS004G015082P04AtanUp : Rat := ((2804672647 : Rat) / 137438953472)
def q11EdgeS004G015082P04AtanIndex : Nat := 2
theorem q11EdgeS004G015082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P04AtanArgument = q11EdgeS004G015082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P04AtanArgument = N3.frac (7535977260475182299) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (7535977260475182299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7535977260475182299 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P04AtanMagnitude = N3.frac (7535977260475182299) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7535977260475182299 : Int) * 3962200579687500000 = (7535977260475182299 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082P04AtanArgument = q11EdgeS004G015082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P04AtanMagnitude = q11EdgeS004G015082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P04AtanMagnitude = N3.frac (7535977260475182299) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (7535977260475182299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3573776680787682298 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (7535977260475182299 : Int) = (3962200579687500000 : Int) * 1 * (7535977260475182299 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P04AtanMagnitude) = N3.frac (3962200579687500000) (7535977260475182299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P04AtanReduced = N3.frac (3962200579687500000) (7535977260475182299) := rfl
  have hInt14 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 7535977260475182299 = (3962200579687500000 : Int) * 7535977260475182299 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P04AtanMagnitude) = q11EdgeS004G015082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P04AtanIndex_exact : atIdx q11EdgeS004G015082P04AtanReduced = q11EdgeS004G015082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P04AtanReduced = N3.frac (3962200579687500000) (7535977260475182299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7535977260475182299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7535977260475182298 rfl
  have hInt12 : (1 : Int) * 7535977260475182299 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24161627377024817701 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7535977260475182299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7535977260475182298 rfl
  have hInt24 : (3 : Int) * 7535977260475182299 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9089672856074453103 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7535977260475182299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7535977260475182298 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3962200579687500000 : Int) * 8 < (5 : Int) * 7535977260475182299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5982281664875911494 rfl
  have hBridge37 : q11EdgeS004G015082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G015082P04AtanIndex]
theorem q11EdgeS004G015082P04AtanRatio_exact : (q11EdgeS004G015082P04AtanReduced - (q11EdgeS004G015082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P04AtanReduced * ((q11EdgeS004G015082P04AtanIndex : Rat) / 4)) = q11EdgeS004G015082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P04AtanReduced = N3.frac (3962200579687500000) (7535977260475182299) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G015082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15071954520950364598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 2 - (1 : Int) * 7535977260475182299) * (15071954520950364598 : Int) = (388423898899817701 : Int) * 7535977260475182299 * 2 := rfl
  have hBridge16 : (q11EdgeS004G015082P04AtanReduced - ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (388423898899817701) (15071954520950364598) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (1 : Int) * (7535977260475182299 : Int) = (1981100289843750000 : Int) * 7535977260475182299 * 2 := rfl
  have hBridge22 : (q11EdgeS004G015082P04AtanReduced * ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1981100289843750000) (7535977260475182299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7535977260475182299 + (1981100289843750000 : Int) * 1) * (7535977260475182299 : Int) = (9517077550318932299 : Int) * 1 * 7535977260475182299 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P04AtanReduced * ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9517077550318932299) (7535977260475182299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15071954520950364598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7535977260475182299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19034155100637864598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9517077550318932299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (388423898899817701 : Int) * 7535977260475182299 * (19034155100637864598 : Int) = (388423898899817701 : Int) * 15071954520950364598 * (9517077550318932299 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P04AtanReduced - ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P04AtanReduced * ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (388423898899817701) (19034155100637864598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P04AtanRatio = N3.frac (388423898899817701) (19034155100637864598) := rfl
  have hInt35 : (19034155100637864598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19034155100637864598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (388423898899817701 : Int) * 19034155100637864598 = (388423898899817701 : Int) * 19034155100637864598 := rfl
  have hBridge38 : ((q11EdgeS004G015082P04AtanReduced - ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P04AtanReduced * ((q11EdgeS004G015082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P04AtanDown_exact : rdn q11EdgeS004G015082P04AtanRatio = q11EdgeS004G015082P04AtanDown := by
  have hBridge1 : q11EdgeS004G015082P04AtanRatio = N3.frac (388423898899817701) (19034155100637864598) := rfl
  have hInt2 : 0 < (19034155100637864598 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22437381175 : Int) * 19034155100637864598 ≤ (388423898899817701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9356762352803920326 rfl
  have hInt4 : (388423898899817701 : Int) * 1099511627776 < ((22437381175 : Int)+1) * 19034155100637864598 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9677392747833944271 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P04AtanRatio) = N3.frac (22437381175) 1099511627776 := root129_rdn_cert (22437381175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22437381175 : Int) * 1099511627776 = (22437381175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P04AtanRatio) = q11EdgeS004G015082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P04AtanUp_exact : rup q11EdgeS004G015082P04AtanRatio = q11EdgeS004G015082P04AtanUp := by
  have hBridge1 : q11EdgeS004G015082P04AtanRatio = N3.frac (388423898899817701) (19034155100637864598) := rfl
  have hInt2 : 0 < (19034155100637864598 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22437381176 : Int)-1) * 19034155100637864598 < (388423898899817701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9356762352803920325 rfl
  have hInt4 : (388423898899817701 : Int) * 1099511627776 ≤ (22437381176 : Int) * 19034155100637864598 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9677392747833944272 rfl
  have hBridge5 : (rup q11EdgeS004G015082P04AtanRatio) = N3.frac (22437381176) 1099511627776 := root129_rup_cert (22437381176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P04AtanUp = N3.frac (2804672647) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22437381176 : Int) * 137438953472 = (2804672647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P04AtanRatio) = q11EdgeS004G015082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P04AtanH0 : Rat := ((162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G015082P04AtanH1 : Rat := ((44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G015082P04AtanH2 : Rat := ((111278266032283998997495207591183588397874140528742771390321623037581355263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G015082P04AtanH3 : Rat := ((13149255869464638074575171468511328304622303534909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G015082P04AtanH4 : Rat := ((1208513917372271883849301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G015082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P04AtanP1 : Rat := ((503436073992244380625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082P04AtanP2 : Rat := ((253447880596724558860883482131889875390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082P04AtanP3 : Rat := ((127594805969270143878996448865687993203365914983304133056640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082P04AtanP4 : Rat := ((64235828178971549130532466094406734092862293251819515288549659543054589996337890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082P04AtanP5 : Rat := ((32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082P04AtanP6 : Rat := ((16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082P04AtanH6_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 6 0 = q11EdgeS004G015082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P04AtanH5_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 5 1 = q11EdgeS004G015082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-503436073992244380625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH6)) = q11EdgeS004G015082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P04AtanDown ^ 2) 5 0 q11EdgeS004G015082P04AtanH6 q11EdgeS004G015082P04AtanH5 q11EdgeS004G015082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1307dbf8b279b4f6 : q11EdgeS004G015082P04AtanH4 = N3.frac (1208513917372271883849301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanH4_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 4 2 = q11EdgeS004G015082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH4 = N3.frac (1208513917372271883849301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1307dbf8b279b4f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-503436073992244380625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-45766915817476761875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH5) = N3.frac (-45766915817476761875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-45766915817476761875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208513917372271883849301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH5)) = N3.frac (1208513917372271883849301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208513917372271883849301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208513917372271883849301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH5)) = q11EdgeS004G015082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P04AtanDown ^ 2) 4 1 q11EdgeS004G015082P04AtanH5 q11EdgeS004G015082P04AtanH4 q11EdgeS004G015082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1dc5b859c8601a2d : q11EdgeS004G015082P04AtanH3 = N3.frac (13149255869464638074575171468511328304622303534909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanH3_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 3 3 = q11EdgeS004G015082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH3 = N3.frac (13149255869464638074575171468511328304622303534909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dc5b859c8601a2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P04AtanH4 = N3.frac (1208513917372271883849301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1307dbf8b279b4f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-503436073992244380625 : Int) * (1208513917372271883849301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-608409501926884179713146562174124611584193125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH4) = N3.frac (-608409501926884179713146562174124611584193125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-608409501926884179713146562174124611584193125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13149255869464638074575171468511328304622303534909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH4)) = N3.frac (13149255869464638074575171468511328304622303534909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13149255869464638074575171468511328304622303534909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13149255869464638074575171468511328304622303534909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH4)) = q11EdgeS004G015082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P04AtanDown ^ 2) 3 2 q11EdgeS004G015082P04AtanH4 q11EdgeS004G015082P04AtanH3 q11EdgeS004G015082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_558222a9a1193108 : q11EdgeS004G015082P04AtanH2 = N3.frac (111278266032283998997495207591183588397874140528742771390321623037581355263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanH2_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 2 4 = q11EdgeS004G015082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH2 = N3.frac (111278266032283998997495207591183588397874140528742771390321623037581355263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_558222a9a1193108
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P04AtanH3 = N3.frac (13149255869464638074575171468511328304622303534909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dc5b859c8601a2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-503436073992244380625 : Int) * (13149255869464638074575171468511328304622303534909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-6619809750842753250506991124055619851468994884244594267913528770738125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH3) = N3.frac (-6619809750842753250506991124055619851468994884244594267913528770738125) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-6619809750842753250506991124055619851468994884244594267913528770738125 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111278266032283998997495207591183588397874140528742771390321623037581355263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH3)) = N3.frac (111278266032283998997495207591183588397874140528742771390321623037581355263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111278266032283998997495207591183588397874140528742771390321623037581355263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111278266032283998997495207591183588397874140528742771390321623037581355263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH3)) = q11EdgeS004G015082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P04AtanDown ^ 2) 2 3 q11EdgeS004G015082P04AtanH3 q11EdgeS004G015082P04AtanH2 q11EdgeS004G015082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a98b62712f2cbdc6 : q11EdgeS004G015082P04AtanH1 = N3.frac (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanH1_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 1 5 = q11EdgeS004G015082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH1 = N3.frac (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a98b62712f2cbdc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P04AtanH2 = N3.frac (111278266032283998997495207591183588397874140528742771390321623037581355263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_558222a9a1193108
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-503436073992244380625 : Int) * (111278266032283998997495207591183588397874140528742771390321623037581355263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-11204298674391516366452507397078601669558775347310793418305369863432387576418449029996703795875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH2) = N3.frac (-11204298674391516366452507397078601669558775347310793418305369863432387576418449029996703795875) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-11204298674391516366452507397078601669558775347310793418305369863432387576418449029996703795875 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH2)) = N3.frac (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH2)) = q11EdgeS004G015082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P04AtanDown ^ 2) 1 4 q11EdgeS004G015082P04AtanH2 q11EdgeS004G015082P04AtanH1 q11EdgeS004G015082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69c5d8e6c4bfa7bc : q11EdgeS004G015082P04AtanH0 = N3.frac (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanH0_exact : hsum (-q11EdgeS004G015082P04AtanDown ^ 2) 0 6 = q11EdgeS004G015082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge8 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (-503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P04AtanH0 = N3.frac (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69c5d8e6c4bfa7bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P04AtanH1 = N3.frac (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a98b62712f2cbdc6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-503436073992244380625 : Int) * (44844523455664720213929003322163515804987236194142397375469568394403181853817033101452207121872221 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-22576350828572962749833462289647855659859913079594472600999311380358680511231168100176031052443551391709448816538118125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH1) = N3.frac (-22576350828572962749833462289647855659859913079594472600999311380358680511231168100176031052443551391709448816538118125) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-22576350828572962749833462289647855659859913079594472600999311380358680511231168100176031052443551391709448816538118125 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH1)) = N3.frac (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P04AtanDown ^ 2)) * q11EdgeS004G015082P04AtanH1)) = q11EdgeS004G015082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P04AtanDown ^ 2) 0 5 q11EdgeS004G015082P04AtanH1 q11EdgeS004G015082P04AtanH0 q11EdgeS004G015082P04AtanH1_exact hBridge33
theorem q11EdgeS004G015082P04AtanP0_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_02f7414c0c2f7dda : q11EdgeS004G015082P04AtanP1 = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanP1_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP1 = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02f7414c0c2f7dda
  have hBridge2 : q11EdgeS004G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge10 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (503436073992244380625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04AtanP0 * (q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503436073992244380625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (503436073992244380625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P04AtanP0 * (q11EdgeS004G015082P04AtanDown ^ 2)) = q11EdgeS004G015082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04AtanDown ^ 2) 0 q11EdgeS004G015082P04AtanP0 q11EdgeS004G015082P04AtanP1 q11EdgeS004G015082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_907aff18a82ff834 : q11EdgeS004G015082P04AtanP2 = N3.frac (253447880596724558860883482131889875390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanP2_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP2 = N3.frac (253447880596724558860883482131889875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_907aff18a82ff834
  have hBridge2 : q11EdgeS004G015082P04AtanP1 = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02f7414c0c2f7dda
  have hBridge3 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge10 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (503436073992244380625 : Int) * (503436073992244380625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (253447880596724558860883482131889875390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04AtanP1 * (q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (253447880596724558860883482131889875390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253447880596724558860883482131889875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (253447880596724558860883482131889875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P04AtanP1 * (q11EdgeS004G015082P04AtanDown ^ 2)) = q11EdgeS004G015082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04AtanDown ^ 2) 1 q11EdgeS004G015082P04AtanP1 q11EdgeS004G015082P04AtanP2 q11EdgeS004G015082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e86cef4e6263b897 : q11EdgeS004G015082P04AtanP3 = N3.frac (127594805969270143878996448865687993203365914983304133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanP3_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP3 = N3.frac (127594805969270143878996448865687993203365914983304133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e86cef4e6263b897
  have hBridge2 : q11EdgeS004G015082P04AtanP2 = N3.frac (253447880596724558860883482131889875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_907aff18a82ff834
  have hBridge3 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge10 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253447880596724558860883482131889875390625 : Int) * (503436073992244380625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (127594805969270143878996448865687993203365914983304133056640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04AtanP2 * (q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (127594805969270143878996448865687993203365914983304133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127594805969270143878996448865687993203365914983304133056640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (127594805969270143878996448865687993203365914983304133056640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P04AtanP2 * (q11EdgeS004G015082P04AtanDown ^ 2)) = q11EdgeS004G015082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04AtanDown ^ 2) 2 q11EdgeS004G015082P04AtanP2 q11EdgeS004G015082P04AtanP3 q11EdgeS004G015082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec852b9dc0d19b43 : q11EdgeS004G015082P04AtanP4 = N3.frac (64235828178971549130532466094406734092862293251819515288549659543054589996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanP4_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP4 = N3.frac (64235828178971549130532466094406734092862293251819515288549659543054589996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec852b9dc0d19b43
  have hBridge2 : q11EdgeS004G015082P04AtanP3 = N3.frac (127594805969270143878996448865687993203365914983304133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e86cef4e6263b897
  have hBridge3 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge10 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127594805969270143878996448865687993203365914983304133056640625 : Int) * (503436073992244380625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64235828178971549130532466094406734092862293251819515288549659543054589996337890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04AtanP3 * (q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (64235828178971549130532466094406734092862293251819515288549659543054589996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64235828178971549130532466094406734092862293251819515288549659543054589996337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64235828178971549130532466094406734092862293251819515288549659543054589996337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P04AtanP3 * (q11EdgeS004G015082P04AtanDown ^ 2)) = q11EdgeS004G015082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04AtanDown ^ 2) 3 q11EdgeS004G015082P04AtanP3 q11EdgeS004G015082P04AtanP4 q11EdgeS004G015082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7731b769c4051bc9 : q11EdgeS004G015082P04AtanP5 = N3.frac (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanP5_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP5 = N3.frac (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7731b769c4051bc9
  have hBridge2 : q11EdgeS004G015082P04AtanP4 = N3.frac (64235828178971549130532466094406734092862293251819515288549659543054589996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec852b9dc0d19b43
  have hBridge3 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge10 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64235828178971549130532466094406734092862293251819515288549659543054589996337890625 : Int) * (503436073992244380625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04AtanP4 * (q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P04AtanP4 * (q11EdgeS004G015082P04AtanDown ^ 2)) = q11EdgeS004G015082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04AtanDown ^ 2) 4 q11EdgeS004G015082P04AtanP4 q11EdgeS004G015082P04AtanP5 q11EdgeS004G015082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d3c34617dbd75d2 : q11EdgeS004G015082P04AtanP6 = N3.frac (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanP6_exact : (q11EdgeS004G015082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P04AtanP6 = N3.frac (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d3c34617dbd75d2
  have hBridge2 : q11EdgeS004G015082P04AtanP5 = N3.frac (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7731b769c4051bc9
  have hBridge3 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437381175 : Int) * (22437381175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503436073992244380625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P04AtanDown ^ 2) = (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanDown) := pow_two q11EdgeS004G015082P04AtanDown
  have hBridge10 : (q11EdgeS004G015082P04AtanDown ^ 2) = N3.frac (503436073992244380625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32338633148061817418379375546095717572764232891271634282699674567617052300234254208833126926422119140625 : Int) * (503436073992244380625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P04AtanP5 * (q11EdgeS004G015082P04AtanDown ^ 2)) = N3.frac (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P04AtanP5 * (q11EdgeS004G015082P04AtanDown ^ 2)) = q11EdgeS004G015082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P04AtanDown ^ 2) 5 q11EdgeS004G015082P04AtanP5 q11EdgeS004G015082P04AtanP6 q11EdgeS004G015082P04AtanP5_exact hBridge19
def q11EdgeS004G015082P04AtanSeries : QI := ⟨((57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575 : Rat) / (819 * 2 ^ 520)), ((57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G015082P04AtanShifted : QI := ⟨((648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883 : Rat) / (390529632568359375 * 2 ^ 520)), ((129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G015082P04AtanPositive : QI := ⟨((291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991 : Rat) / (78105926513671875 * 2 ^ 520)), ((1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G015082P04AtanValue : QI := ⟨((1194888621489 : Rat) / 1099511627776), ((1194888621491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d8bae279a1efe11d : q11EdgeS004G015082P04AtanSeries.lo = N3.frac (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_081c2c6fc725fc14 : q11EdgeS004G015082P04AtanSeries.hi = N3.frac (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanSeries_exact : atser q11EdgeS004G015082P04AtanRatio = q11EdgeS004G015082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P04AtanRatio q11EdgeS004G015082P04AtanDown q11EdgeS004G015082P04AtanUp q11EdgeS004G015082P04AtanH0 q11EdgeS004G015082P04AtanP6 q11EdgeS004G015082P04AtanSeries
    q11EdgeS004G015082P04AtanDown_exact q11EdgeS004G015082P04AtanUp_exact q11EdgeS004G015082P04AtanH0_exact q11EdgeS004G015082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P04AtanDown = N3.frac (22437381175) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P04AtanUp = N3.frac (2804672647) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G015082P04AtanH0 = N3.frac (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69c5d8e6c4bfa7bc
  have hBridge7 : q11EdgeS004G015082P04AtanP6 = N3.frac (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d3c34617dbd75d2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22437381175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22437381175 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G015082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (22437381175 : Int) * (162659165968646668185573074373900100227111605035161486835730540150680441506549764093567481225596239829070190385466553964563 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (3649645708446113392973448705543821020166407151439967557813030738949459001699748316073701941843358999691564707508533251516607473301525 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanH0) = N3.frac (3649645708446113392973448705543821020166407151439967557813030738949459001699748316073701941843358999691564707508533251516607473301525) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22437381175 : Int) * (16280434510335695940609602792630338516959533581591602173927571730167956522099796660812840442000937031584110319614410400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) = N3.frac (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) / (13 : Rat)) = N3.frac (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((3649645708446113392973448705543821020166407151439967557813030738949459001699748316073701941843358999691564707508533251516607473301525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanH0) - ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) / (13 : Rat))) = N3.frac (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((3649645708446113392973448705543821020166407151439967557813030738949459001699748316073701941843358999691564707508533251516607473301525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (365290314803026487028357819723591386174305257020383741155371573751932687257180449068649886331630503884825697314439605176448822021484375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (57357962082021010549376084649221548134016365824281627572507653479497714352873841853398297382068246886019768075288021086090817141713702162854748391622213854825 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanH0) + ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) / (13 : Rat))) = N3.frac (57357962082021010549376084649221548134016365824281627572507653479497714352873841853398297382068246886019768075288021086090817141713702162854748391622213854825) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2804672647 : Int) * 1099511627776 - (22437381175 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G015082P04AtanUp - q11EdgeS004G015082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((57357962082021010549376084649221548134016365824281627572507653479497714352873841853398297382068246886019768075288021086090817141713702162854748391622213854825 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanH0) + ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P04AtanUp - q11EdgeS004G015082P04AtanDown)) = N3.frac (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G015082P04AtanSeries.lo = N3.frac (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8bae279a1efe11d
  have hBridge52 : q11EdgeS004G015082P04AtanSeries.hi = N3.frac (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_081c2c6fc725fc14
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanH0) - ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) / (13 : Rat))) = q11EdgeS004G015082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanH0) + ((q11EdgeS004G015082P04AtanDown * q11EdgeS004G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P04AtanUp - q11EdgeS004G015082P04AtanDown)) = q11EdgeS004G015082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c2b0976f47635474 : q11EdgeS004G015082P04AtanShifted.lo = N3.frac (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90bfefe495b2db6b : q11EdgeS004G015082P04AtanShifted.hi = N3.frac (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanShifted_exact : atanS q11EdgeS004G015082P04AtanReduced = q11EdgeS004G015082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P04AtanReduced q11EdgeS004G015082P04AtanRatio q11EdgeS004G015082P04AtanIndex q11EdgeS004G015082P04AtanSeries q11EdgeS004G015082P04AtanShifted
    q11EdgeS004G015082P04AtanIndex_exact q11EdgeS004G015082P04AtanRatio_exact q11EdgeS004G015082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P04AtanSeries.lo = N3.frac (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8bae279a1efe11d
  have hBridge9 : q11EdgeS004G015082P04AtanSeries.hi = N3.frac (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_081c2c6fc725fc14
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (57357962082021010549330058069556366796650792738996455057849691017113146001488265035105553863473842149437118189610235642601329103852082772602515840047506823575 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G015082P04AtanSeries.lo) = N3.frac (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (57357962084577722612084882286723076265216969028689729451350264852051363902807021307491685424946777584428767999667919342679249165865074054936085497288065508969 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G015082P04AtanSeries.hi) = N3.frac (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P04AtanShifted.lo = N3.frac (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2b0976f47635474
  have hBridge21 : q11EdgeS004G015082P04AtanShifted.hi = N3.frac (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90bfefe495b2db6b
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G015082P04AtanSeries.lo) = q11EdgeS004G015082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G015082P04AtanSeries.hi) = q11EdgeS004G015082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_99987f5b05933411 : q11EdgeS004G015082P04AtanPositive.lo = N3.frac (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_491330634d531599 : q11EdgeS004G015082P04AtanPositive.hi = N3.frac (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P04AtanPositive_exact : atanP q11EdgeS004G015082P04AtanMagnitude = q11EdgeS004G015082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P04AtanMagnitude q11EdgeS004G015082P04AtanReduced q11EdgeS004G015082P04AtanShifted q11EdgeS004G015082P04AtanPositive
    q11EdgeS004G015082P04AtanReduced_exact q11EdgeS004G015082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P04AtanMagnitude = N3.frac (7535977260475182299) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (7535977260475182299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3573776680787682298 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P04AtanShifted.lo = N3.frac (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2b0976f47635474
  have hBridge24 : q11EdgeS004G015082P04AtanShifted.hi = N3.frac (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90bfefe495b2db6b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (129769689306771649834100957575532133480462229350852312978781417231365843618575175549003224321047847922788925246441218851595011613509920661071259988119117901380729778373943321 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P04AtanShifted.hi) = N3.frac (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (648848446532639113854816674255476775082225971875703832828719437578973678071711084225556105595396235583556825070006811926345723187899581421534921656462420975945831306599210883 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P04AtanShifted.lo) = N3.frac (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P04AtanPositive.lo = N3.frac (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99987f5b05933411
  have hBridge46 : q11EdgeS004G015082P04AtanPositive.hi = N3.frac (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_491330634d531599
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P04AtanShifted.hi) = q11EdgeS004G015082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P04AtanShifted.lo) = q11EdgeS004G015082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P04AtanValue_exact : atanI q11EdgeS004G015082P04AtanArgument = q11EdgeS004G015082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P04AtanArgument q11EdgeS004G015082P04AtanMagnitude q11EdgeS004G015082P04AtanPositive q11EdgeS004G015082P04AtanValue
    q11EdgeS004G015082P04AtanMagnitude_exact q11EdgeS004G015082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P04AtanArgument = N3.frac (7535977260475182299) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (7535977260475182299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7535977260475182299 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P04AtanPositive.lo = N3.frac (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99987f5b05933411
  have hBridge10 : q11EdgeS004G015082P04AtanPositive.hi = N3.frac (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_491330634d531599
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1194888621489 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254832162326488126488428372855844875877851659609203262059287539729709635403077932020520066735468967642872016949540802920888203482686757679084825876719678224916470226030166016 rfl
  have hInt13 : (291346183028873748892680290203838747554618367266091806255541897799045377366601218134789611091677376649696107953519746501318246849394299255421535866037517446682632398574165991 : Int) * 1099511627776 < ((1194888621489 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13258528460205892665651863314335494688691323961723744199394023317363722522464914024419753826022582827785602480506366894766689828421256011982780532850216175083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P04AtanPositive.lo) = N3.frac (1194888621489) 1099511627776 := root129_rdn_cert (1194888621489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1194888621491 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1274160820499636770395747267336340451834816767205286789509365604482634629450283522547300162109895554082402728157805260940082395744174456154103724852313528564090917203803635711 rfl
  have hInt17 : (1456730915145587879785791831911044980572029017113271272607060712162355602010637923269584905416368458429991836443835303599987009612372697406320429947098456106647669738380583037 : Int) * 1099511627776 ≤ (1194888621491 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66292633433833325374653913514561400997898150649348241784042210752732160177430707677398940697562198270885368992430588138192070811365612301234307195535943435909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS004G015082P04AtanPositive.hi) = N3.frac (1194888621491) 1099511627776 := root129_rup_cert (1194888621491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P04AtanValue.lo = N3.frac (1194888621489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082P04AtanValue.hi = N3.frac (1194888621491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194888621489 : Int) * 1099511627776 = (1194888621489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P04AtanPositive.lo) = q11EdgeS004G015082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1194888621491 : Int) * 1099511627776 = (1194888621491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P04AtanPositive.hi) = q11EdgeS004G015082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P04 : EV := ⟨⟨((13717623935 : Rat) / 1099511627776), ((13717623939 : Rat) / 1099511627776)⟩, ⟨((120319401939 : Rat) / 274877906944), ((481277607757 : Rat) / 1099511627776)⟩, ⟨((1194888621489 : Rat) / 1099511627776), ((1194888621491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082P04AtU_exact : edge q11EdgeS004G015082P04U q11EdgeS004G015082Y = q11EdgeS004G015082P04 := by
  refine q11Edge082_exact q11EdgeS004G015082P04U q11EdgeS004G015082Y q11EdgeS004G015082P04LogArgument q11EdgeS004G015082P04AtanArgument q11EdgeS004G015082P04LogValue q11EdgeS004G015082P04AtanValue q11EdgeS004G015082P04
    q11EdgeS004G015082P04LogArgument_exact q11EdgeS004G015082P04AtanArgument_exact q11EdgeS004G015082P04LogValue_exact q11EdgeS004G015082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P04U = N3.frac (7535977260475182299) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (7535977260475182299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7535977260475182299 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P04LogValue.lo = N3.frac (120319401939) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G015082P04LogValue.hi = N3.frac (481277607757) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (120319401939 : Int) * (274877906944 : Int) = (120319401939 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) = N3.frac (120319401939) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481277607757 : Int) * (1099511627776 : Int) = (481277607757 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) = N3.frac (481277607757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P04AtanValue.lo = N3.frac (1194888621489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082P04AtanValue.hi = N3.frac (1194888621491) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((120319401939 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-154558505005 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) - (1 : Rat)) = N3.frac (-154558505005) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (302141030417907751787167744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7535977260475182299 : Int) * (-154558505005 : Int) * (302141030417907751787167744000 : Int) = (-232949875826143930407655781299 : Int) * 5495913327066005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) - (1 : Rat))) = N3.frac (-232949875826143930407655781299) (302141030417907751787167744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1194888621489 : Int) * (302141030417907751787167744 : Int) = (236719419436285678470234375 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.lo) = N3.frac (236719419436285678470234375) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (302141030417907751787167744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (302141030417907751787167744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-232949875826143930407655781299 : Int) * 302141030417907751787167744 + (236719419436285678470234375 : Int) * 302141030417907751787167744000) * (302141030417907751787167744000 : Int) = (3769543610141748062578593701 : Int) * 302141030417907751787167744000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.lo)) = N3.frac (3769543610141748062578593701) (302141030417907751787167744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481277607757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-618234020019 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) - (1 : Rat)) = N3.frac (-618234020019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7535977260475182299 : Int) * (-618234020019 : Int) * (6042820608358155035743354880000 : Int) = (-4658997516515342630892640443681 : Int) * 5495913327066005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4658997516515342630892640443681) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1194888621491 : Int) * (302141030417907751787167744 : Int) = (236719419436681898528203125 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.hi) = N3.frac (236719419436681898528203125) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6042820608358155035743354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4658997516515342630892640443681 : Int) * 302141030417907751787167744 + (236719419436681898528203125 : Int) * 6042820608358155035743354880000) * (6042820608358155035743354880000 : Int) = (75390872218295339671422056319 : Int) * 6042820608358155035743354880000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.hi)) = N3.frac (75390872218295339671422056319) (6042820608358155035743354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (302141030417907751787167744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (13717623935 : Int) * 302141030417907751787167744000 ≤ (3769543610141748062578593701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153318525842192601165097598976 rfl
  have hInt80 : (3769543610141748062578593701 : Int) * 1099511627776 < ((13717623935 : Int)+1) * 302141030417907751787167744000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148822504575715150622070145023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.lo))) = N3.frac (13717623935) 1099511627776 := root129_rdn_cert (13717623935 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6042820608358155035743354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((13717623939 : Int)-1) * 6042820608358155035743354880000 < (75390872218295339671422056319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936774534211803605695719276543 rfl
  have hInt84 : (75390872218295339671422056319 : Int) * 1099511627776 ≤ (13717623939 : Int) * 6042820608358155035743354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4106046074146351430047635603456 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.hi))) = N3.frac (13717623939) 1099511627776 := root129_rup_cert (13717623939 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P04.g.lo = N3.frac (13717623935) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13717623935 : Int) * 1099511627776 = (13717623935 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.lo))) = q11EdgeS004G015082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P04.g.hi = N3.frac (13717623939) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13717623939 : Int) * 1099511627776 = (13717623939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P04AtanValue.hi))) = q11EdgeS004G015082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P04.l.lo = N3.frac (120319401939) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (120319401939 : Int) * 274877906944 = (120319401939 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.lo) = q11EdgeS004G015082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P04.l.hi = N3.frac (481277607757) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481277607757 : Int) * 1099511627776 = (481277607757 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P04LogValue.hi) = q11EdgeS004G015082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P04.a.lo = N3.frac (1194888621489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1194888621489 : Int) * 1099511627776 = (1194888621489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082P04AtanValue.lo = q11EdgeS004G015082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P04.a.hi = N3.frac (1194888621491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1194888621491 : Int) * 1099511627776 = (1194888621491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082P04AtanValue.hi = q11EdgeS004G015082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P04_exact : edge (q11EdgeS004G015082X - pinnedEdge 4) q11EdgeS004G015082Y = q11EdgeS004G015082P04 := by
  rw [q11EdgeS004G015082P04U_exact]
  exact q11EdgeS004G015082P04AtU_exact

end Li2Lean.P0.Q11Data
end
