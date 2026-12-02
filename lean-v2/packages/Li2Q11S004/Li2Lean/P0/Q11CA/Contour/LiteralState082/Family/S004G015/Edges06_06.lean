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
def q11EdgeS004G015082P06U : Rat := ((6161998928708681049 : Rat) / 5495913327066005000)
def q11EdgeS004G015082P06LogArgument : Rat := ((53669264231082893950563716023211740401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082P06AtanArgument : Rat := ((2053999642902893683 : Rat) / 1320733526562500000)
theorem q11EdgeS004G015082P06U_exact : q11EdgeS004G015082X - pinnedEdge 6 = q11EdgeS004G015082P06U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (32 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (6161998928708681049 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 6) = N3.frac (6161998928708681049) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P06U = N3.frac (6161998928708681049) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6161998928708681049 : Int) * 5495913327066005000 = (6161998928708681049 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 6) = q11EdgeS004G015082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P06LogArgument_exact : q11EdgeS004G015082P06U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P06LogArgument := by
  have hBridge1 : q11EdgeS004G015082P06U = N3.frac (6161998928708681049) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6161998928708681049 : Int) * (6161998928708681049 : Int) * (30205063298621724447301626660025000000 : Int) = (37970230797406932912966059773211740401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082P06U * q11EdgeS004G015082P06U) = N3.frac (37970230797406932912966059773211740401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06U ^ 2) = (q11EdgeS004G015082P06U * q11EdgeS004G015082P06U) := pow_two q11EdgeS004G015082P06U
  have hBridge8 : (q11EdgeS004G015082P06U ^ 2) = N3.frac (37970230797406932912966059773211740401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37970230797406932912966059773211740401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (53669264231082893950563716023211740401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P06U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (53669264231082893950563716023211740401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P06LogArgument = N3.frac (53669264231082893950563716023211740401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53669264231082893950563716023211740401 : Int) * 30205063298621724447301626660025000000 = (53669264231082893950563716023211740401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P06U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P06AtanArgument_exact : q11EdgeS004G015082P06U / q11EdgeS004G015082Y = q11EdgeS004G015082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P06U = N3.frac (6161998928708681049) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6161998928708681049 : Int) * 1099182665413201 * (1320733526562500000 : Int) = (2053999642902893683 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P06U / q11EdgeS004G015082Y) = N3.frac (2053999642902893683) (1320733526562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P06AtanArgument = N3.frac (2053999642902893683) (1320733526562500000) := rfl
  have hInt10 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2053999642902893683 : Int) * 1320733526562500000 = (2053999642902893683 : Int) * 1320733526562500000 := rfl
  have hBridge13 : (q11EdgeS004G015082P06U / q11EdgeS004G015082Y) = q11EdgeS004G015082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P06LogK : Int := 1
def q11EdgeS004G015082P06LogDown : Rat := ((976822652097 : Rat) / 1099511627776)
def q11EdgeS004G015082P06LogUp : Rat := ((488411326049 : Rat) / 549755813888)
def q11EdgeS004G015082P06LogY : Rat := ((-122688975679 : Rat) / 2076334279873)
theorem q11EdgeS004G015082P06LogK_exact : logRed q11EdgeS004G015082P06LogArgument = q11EdgeS004G015082P06LogK := by
  have hBridge1 : q11EdgeS004G015082P06LogArgument = N3.frac (53669264231082893950563716023211740401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8739225411580626698441980439558580399 : Int) * 53669264231082893950563716023211740401 + (15528118353935607758356357907485289347 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P06LogArgument.num = (53669264231082893950563716023211740401 : Int) ∧ q11EdgeS004G015082P06LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-8739225411580626698441980439558580399) (15528118353935607758356357907485289347) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 53669264231082893950563716023211740401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53669264231082893950563716023211740401 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53669264231082893950563716023211740401 = 125 := N3.log2 hInt5 hInt6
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
  have hInt21 : (53669264231082893950563716023211740401 : Int) * 1 * (60410126597243448894603253320050000000 : Int) = (53669264231082893950563716023211740401 : Int) * 30205063298621724447301626660025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P06LogArgument / pow2z (1 : Int)) = N3.frac (53669264231082893950563716023211740401) (60410126597243448894603253320050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (53669264231082893950563716023211740401 : Int) * 3 ≤ (4 : Int) * 60410126597243448894603253320050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80632713695725113726721865210564778797 rfl
  have hBridge42 : (q11EdgeS004G015082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (60410126597243448894603253320050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60410126597243448894603253320049999999 rfl
  have hInt45 : (2 : Int) * 60410126597243448894603253320050000000 ≤ (53669264231082893950563716023211740401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40187539498761784062484641429535221203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53669264231082893950563716023211740401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G015082P06LogDown_exact : rdn (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK) = q11EdgeS004G015082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogArgument = N3.frac (53669264231082893950563716023211740401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60410126597243448894603253320050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53669264231082893950563716023211740401 : Int) * 1 * (60410126597243448894603253320050000000 : Int) = (53669264231082893950563716023211740401 : Int) * 30205063298621724447301626660025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK) = N3.frac (53669264231082893950563716023211740401) (60410126597243448894603253320050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (60410126597243448894603253320050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (976822652097 : Int) * 60410126597243448894603253320050000000 ≤ (53669264231082893950563716023211740401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23341823987661738789392743172602978176 rfl
  have hInt18 : (53669264231082893950563716023211740401 : Int) * 1099511627776 < ((976822652097 : Int)+1) * 60410126597243448894603253320050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37068302609581710105210510147447021823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK)) = N3.frac (976822652097) 1099511627776 := root129_rdn_cert (976822652097 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P06LogDown = N3.frac (976822652097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (976822652097 : Int) * 1099511627776 = (976822652097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK)) = q11EdgeS004G015082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P06LogUp_exact : rup (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK) = q11EdgeS004G015082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogArgument = N3.frac (53669264231082893950563716023211740401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60410126597243448894603253320050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53669264231082893950563716023211740401 : Int) * 1 * (60410126597243448894603253320050000000 : Int) = (53669264231082893950563716023211740401 : Int) * 30205063298621724447301626660025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK) = N3.frac (53669264231082893950563716023211740401) (60410126597243448894603253320050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (60410126597243448894603253320050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((976822652098 : Int)-1) * 60410126597243448894603253320050000000 < (53669264231082893950563716023211740401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23341823987661738789392743172602978175 rfl
  have hInt18 : (53669264231082893950563716023211740401 : Int) * 1099511627776 ≤ (976822652098 : Int) * 60410126597243448894603253320050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37068302609581710105210510147447021824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK)) = N3.frac (976822652098) 1099511627776 := root129_rup_cert (976822652098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P06LogUp = N3.frac (488411326049) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (976822652098 : Int) * 549755813888 = (488411326049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P06LogArgument / pow2z q11EdgeS004G015082P06LogK)) = q11EdgeS004G015082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P06LogY_exact : logCoordinate q11EdgeS004G015082P06LogDown = q11EdgeS004G015082P06LogY := by
  have hBridge1 : q11EdgeS004G015082P06LogDown = N3.frac (976822652097) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((976822652097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-122688975679 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P06LogDown - (1 : Rat)) = N3.frac (-122688975679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((976822652097 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2076334279873 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P06LogDown + (1 : Rat)) = N3.frac (2076334279873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-122688975679 : Int) * 1099511627776 * (2076334279873 : Int) = (-122688975679 : Int) * 1099511627776 * (2076334279873 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P06LogDown - (1 : Rat)) / (q11EdgeS004G015082P06LogDown + (1 : Rat))) = N3.frac (-122688975679) (2076334279873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P06LogDown = ((q11EdgeS004G015082P06LogDown - (1 : Rat)) / (q11EdgeS004G015082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P06LogDown = N3.frac (-122688975679) (2076334279873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt23 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-122688975679 : Int) * 2076334279873 = (-122688975679 : Int) * 2076334279873 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P06LogDown = q11EdgeS004G015082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P06LogH0 : Rat := ((738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636 : Rat) / 737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255)
def q11EdgeS004G015082P06LogH1 : Rat := ((57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741 : Rat) / 170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095)
def q11EdgeS004G015082P06LogH2 : Rat := ((7952497551097112973548961657769305933143516682773826554154272738551431787936 : Rat) / 39663299902510572811600059671793304505897204851347703999887659727482371571055)
def q11EdgeS004G015082P06LogH3 : Rat := ((263576932736830142398865156436030367051837243721945 : Rat) / 1840027404114904343351331214362402881814922335279459)
def q11EdgeS004G015082P06LogH4 : Rat := ((47558277722311484703456788 : Rat) / 426805240135797219796716771)
def q11EdgeS004G015082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P06LogP1 : Rat := ((15052584753162253511041 : Rat) / 4311164041775729492896129)
def q11EdgeS004G015082P06LogP2 : Rat := ((226580307751132740461859273717591131908903681 : Rat) / 18586135395100043872235668831943463452675983184641)
def q11EdgeS004G015082P06LogP3 : Rat := ((3410619285821511858020660675577850771167500747403280783811339041921 : Rat) / 80127878590930450124444564993521827284640817881510513131086181267641154689)
def q11EdgeS004G015082P06LogP4 : Rat := ((51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761 : Rat) / 345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881)
def q11EdgeS004G015082P06LogP5 : Rat := ((772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201 : Rat) / 1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649)
def q11EdgeS004G015082P06LogP6 : Rat := ((11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241 : Rat) / 6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721)
theorem q11EdgeS004G015082P06LogH6_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 6 0 = q11EdgeS004G015082P06LogH6 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P06LogH5_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 5 1 = q11EdgeS004G015082P06LogH5 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15052584753162253511041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4311164041775729492896129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH6)) = q11EdgeS004G015082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 5 0 q11EdgeS004G015082P06LogH6 q11EdgeS004G015082P06LogH5 q11EdgeS004G015082P06LogH6_exact hBridge32
theorem q11EdgeS004G015082P06LogH4_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 4 2 = q11EdgeS004G015082P06LogH4 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH4 = N3.frac (47558277722311484703456788) (426805240135797219796716771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47422804459533024421857419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15052584753162253511041 : Int) * (1 : Int) * (47422804459533024421857419 : Int) = (15052584753162253511041 : Int) * 4311164041775729492896129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH5) = N3.frac (15052584753162253511041) (47422804459533024421857419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47422804459533024421857419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426805240135797219796716771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47422804459533024421857419 + (15052584753162253511041 : Int) * 9) * (426805240135797219796716771 : Int) = (47558277722311484703456788 : Int) * 9 * 47422804459533024421857419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH5)) = N3.frac (47558277722311484703456788) (426805240135797219796716771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426805240135797219796716771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426805240135797219796716771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47558277722311484703456788 : Int) * 426805240135797219796716771 = (47558277722311484703456788 : Int) * 426805240135797219796716771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH5)) = q11EdgeS004G015082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 4 1 q11EdgeS004G015082P06LogH5 q11EdgeS004G015082P06LogH4 q11EdgeS004G015082P06LogH5_exact hBridge32
theorem q11EdgeS004G015082P06LogH3_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 3 3 = q11EdgeS004G015082P06LogH3 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH3 = N3.frac (263576932736830142398865156436030367051837243721945) (1840027404114904343351331214362402881814922335279459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P06LogH4 = N3.frac (47558277722311484703456788) (426805240135797219796716771) := rfl
  have hInt19 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426805240135797219796716771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1840027404114904343351331214362402881814922335279459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15052584753162253511041 : Int) * (47558277722311484703456788 : Int) * (1840027404114904343351331214362402881814922335279459 : Int) = (715875006129521920103554384258526792562624396308 : Int) * 4311164041775729492896129 * 426805240135797219796716771 := rfl
  have hBridge23 : ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH4) = N3.frac (715875006129521920103554384258526792562624396308) (1840027404114904343351331214362402881814922335279459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1840027404114904343351331214362402881814922335279459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1840027404114904343351331214362402881814922335279459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1840027404114904343351331214362402881814922335279459 + (715875006129521920103554384258526792562624396308 : Int) * 7) * (1840027404114904343351331214362402881814922335279459 : Int) = (263576932736830142398865156436030367051837243721945 : Int) * 7 * 1840027404114904343351331214362402881814922335279459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH4)) = N3.frac (263576932736830142398865156436030367051837243721945) (1840027404114904343351331214362402881814922335279459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1840027404114904343351331214362402881814922335279459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1840027404114904343351331214362402881814922335279459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263576932736830142398865156436030367051837243721945 : Int) * 1840027404114904343351331214362402881814922335279459 = (263576932736830142398865156436030367051837243721945 : Int) * 1840027404114904343351331214362402881814922335279459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH4)) = q11EdgeS004G015082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 3 2 q11EdgeS004G015082P06LogH4 q11EdgeS004G015082P06LogH3 q11EdgeS004G015082P06LogH4_exact hBridge32
theorem q11EdgeS004G015082P06LogH2_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 2 4 = q11EdgeS004G015082P06LogH2 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH2 = N3.frac (7952497551097112973548961657769305933143516682773826554154272738551431787936) (39663299902510572811600059671793304505897204851347703999887659727482371571055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P06LogH3 = N3.frac (263576932736830142398865156436030367051837243721945) (1840027404114904343351331214362402881814922335279459) := rfl
  have hInt19 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1840027404114904343351331214362402881814922335279459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7932659980502114562320011934358660901179440970269540799977531945496474314211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15052584753162253511041 : Int) * (263576932736830142398865156436030367051837243721945 : Int) * (7932659980502114562320011934358660901179440970269540799977531945496474314211 : Int) = (3967514118999682245789944682129006392815142500857150835348158610991494745 : Int) * 4311164041775729492896129 * 1840027404114904343351331214362402881814922335279459 := rfl
  have hBridge23 : ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH3) = N3.frac (3967514118999682245789944682129006392815142500857150835348158610991494745) (7932659980502114562320011934358660901179440970269540799977531945496474314211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7932659980502114562320011934358660901179440970269540799977531945496474314211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39663299902510572811600059671793304505897204851347703999887659727482371571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7932659980502114562320011934358660901179440970269540799977531945496474314211 + (3967514118999682245789944682129006392815142500857150835348158610991494745 : Int) * 5) * (39663299902510572811600059671793304505897204851347703999887659727482371571055 : Int) = (7952497551097112973548961657769305933143516682773826554154272738551431787936 : Int) * 5 * 7932659980502114562320011934358660901179440970269540799977531945496474314211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH3)) = N3.frac (7952497551097112973548961657769305933143516682773826554154272738551431787936) (39663299902510572811600059671793304505897204851347703999887659727482371571055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39663299902510572811600059671793304505897204851347703999887659727482371571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39663299902510572811600059671793304505897204851347703999887659727482371571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7952497551097112973548961657769305933143516682773826554154272738551431787936 : Int) * 39663299902510572811600059671793304505897204851347703999887659727482371571055 = (7952497551097112973548961657769305933143516682773826554154272738551431787936 : Int) * 39663299902510572811600059671793304505897204851347703999887659727482371571055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH3)) = q11EdgeS004G015082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 2 3 q11EdgeS004G015082P06LogH3 q11EdgeS004G015082P06LogH2 q11EdgeS004G015082P06LogH3_exact hBridge32
theorem q11EdgeS004G015082P06LogH1_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 1 5 = q11EdgeS004G015082P06LogH1 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH1 = N3.frac (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741) (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P06LogH2 = N3.frac (7952497551097112973548961657769305933143516682773826554154272738551431787936) (39663299902510572811600059671793304505897204851347703999887659727482371571055) := rfl
  have hInt19 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39663299902510572811600059671793304505897204851347703999887659727482371571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15052584753162253511041 : Int) * (7952497551097112973548961657769305933143516682773826554154272738551431787936 : Int) * (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) = (119705643387204561817172053430236809271921494323576647728455145395433126713606842983758232146601376 : Int) * 4311164041775729492896129 * 39663299902510572811600059671793304505897204851347703999887659727482371571055 := rfl
  have hBridge23 : ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH2) = N3.frac (119705643387204561817172053430236809271921494323576647728455145395433126713606842983758232146601376) (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 + (119705643387204561817172053430236809271921494323576647728455145395433126713606842983758232146601376 : Int) * 3) * (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) = (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741 : Int) * 3 * 170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH2)) = N3.frac (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741) (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741 : Int) * 170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 = (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741 : Int) * 170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH2)) = q11EdgeS004G015082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 1 4 q11EdgeS004G015082P06LogH2 q11EdgeS004G015082P06LogH1 q11EdgeS004G015082P06LogH2_exact hBridge32
theorem q11EdgeS004G015082P06LogH0_exact : hsum (q11EdgeS004G015082P06LogY ^ 2) 0 6 = q11EdgeS004G015082P06LogH0 := by
  have hBridge1 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt2 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge6 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge8 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P06LogH0 = N3.frac (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636) (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P06LogH1 = N3.frac (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741) (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095) := rfl
  have hInt19 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15052584753162253511041 : Int) * (57118036416010664111031856846962896632553107729165704570844652772794916044619300041301687301365916741 : Int) * (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) = (859774084086208489635387853830385402042705378662893435418551678743656013484518034666104354193607349486008154239316930237381 : Int) * 4311164041775729492896129 * 170994992317870378647644054380597979469843558704526383769348592882198448753717079594953787207657946095 := rfl
  have hBridge23 : ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH1) = N3.frac (859774084086208489635387853830385402042705378662893435418551678743656013484518034666104354193607349486008154239316930237381) (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 + (859774084086208489635387853830385402042705378662893435418551678743656013484518034666104354193607349486008154239316930237381 : Int) * 1) * (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) = (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636 : Int) * 1 * 737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH1)) = N3.frac (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636) (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636 : Int) * 737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 = (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636 : Int) * 737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P06LogY ^ 2) * q11EdgeS004G015082P06LogH1)) = q11EdgeS004G015082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 0 5 q11EdgeS004G015082P06LogH1 q11EdgeS004G015082P06LogH0 q11EdgeS004G015082P06LogH1_exact hBridge32
theorem q11EdgeS004G015082P06LogP0_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P06LogP0 := by
  have hBridge1 : q11EdgeS004G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P06LogP1_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P06LogP1 := by
  have hBridge1 : q11EdgeS004G015082P06LogP1 = N3.frac (15052584753162253511041) (4311164041775729492896129) := rfl
  have hBridge2 : q11EdgeS004G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt4 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge8 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge10 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15052584753162253511041 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 1 * 4311164041775729492896129 := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogP0 * (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15052584753162253511041 : Int) * 4311164041775729492896129 = (15052584753162253511041 : Int) * 4311164041775729492896129 := rfl
  have hBridge19 : (q11EdgeS004G015082P06LogP0 * (q11EdgeS004G015082P06LogY ^ 2)) = q11EdgeS004G015082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 0 q11EdgeS004G015082P06LogP0 q11EdgeS004G015082P06LogP1 q11EdgeS004G015082P06LogP0_exact hBridge19
theorem q11EdgeS004G015082P06LogP2_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P06LogP2 := by
  have hBridge1 : q11EdgeS004G015082P06LogP2 = N3.frac (226580307751132740461859273717591131908903681) (18586135395100043872235668831943463452675983184641) := rfl
  have hBridge2 : q11EdgeS004G015082P06LogP1 = N3.frac (15052584753162253511041) (4311164041775729492896129) := rfl
  have hBridge3 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt4 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge8 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge10 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge9.trans hBridge8
  have hInt11 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18586135395100043872235668831943463452675983184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15052584753162253511041 : Int) * (15052584753162253511041 : Int) * (18586135395100043872235668831943463452675983184641 : Int) = (226580307751132740461859273717591131908903681 : Int) * 4311164041775729492896129 * 4311164041775729492896129 := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogP1 * (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (226580307751132740461859273717591131908903681) (18586135395100043872235668831943463452675983184641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18586135395100043872235668831943463452675983184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18586135395100043872235668831943463452675983184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226580307751132740461859273717591131908903681 : Int) * 18586135395100043872235668831943463452675983184641 = (226580307751132740461859273717591131908903681 : Int) * 18586135395100043872235668831943463452675983184641 := rfl
  have hBridge19 : (q11EdgeS004G015082P06LogP1 * (q11EdgeS004G015082P06LogY ^ 2)) = q11EdgeS004G015082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 1 q11EdgeS004G015082P06LogP1 q11EdgeS004G015082P06LogP2 q11EdgeS004G015082P06LogP1_exact hBridge19
theorem q11EdgeS004G015082P06LogP3_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P06LogP3 := by
  have hBridge1 : q11EdgeS004G015082P06LogP3 = N3.frac (3410619285821511858020660675577850771167500747403280783811339041921) (80127878590930450124444564993521827284640817881510513131086181267641154689) := rfl
  have hBridge2 : q11EdgeS004G015082P06LogP2 = N3.frac (226580307751132740461859273717591131908903681) (18586135395100043872235668831943463452675983184641) := rfl
  have hBridge3 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt4 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge8 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge10 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge9.trans hBridge8
  have hInt11 : (18586135395100043872235668831943463452675983184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80127878590930450124444564993521827284640817881510513131086181267641154689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226580307751132740461859273717591131908903681 : Int) * (15052584753162253511041 : Int) * (80127878590930450124444564993521827284640817881510513131086181267641154689 : Int) = (3410619285821511858020660675577850771167500747403280783811339041921 : Int) * 18586135395100043872235668831943463452675983184641 * 4311164041775729492896129 := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogP2 * (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (3410619285821511858020660675577850771167500747403280783811339041921) (80127878590930450124444564993521827284640817881510513131086181267641154689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80127878590930450124444564993521827284640817881510513131086181267641154689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80127878590930450124444564993521827284640817881510513131086181267641154689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3410619285821511858020660675577850771167500747403280783811339041921 : Int) * 80127878590930450124444564993521827284640817881510513131086181267641154689 = (3410619285821511858020660675577850771167500747403280783811339041921 : Int) * 80127878590930450124444564993521827284640817881510513131086181267641154689 := rfl
  have hBridge19 : (q11EdgeS004G015082P06LogP2 * (q11EdgeS004G015082P06LogY ^ 2)) = q11EdgeS004G015082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 2 q11EdgeS004G015082P06LogP2 q11EdgeS004G015082P06LogP3 q11EdgeS004G015082P06LogP2_exact hBridge19
theorem q11EdgeS004G015082P06LogP4_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P06LogP4 := by
  have hBridge1 : q11EdgeS004G015082P06LogP4 = N3.frac (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761) (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881) := rfl
  have hBridge2 : q11EdgeS004G015082P06LogP3 = N3.frac (3410619285821511858020660675577850771167500747403280783811339041921) (80127878590930450124444564993521827284640817881510513131086181267641154689) := rfl
  have hBridge3 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt4 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge8 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge10 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge9.trans hBridge8
  have hInt11 : (80127878590930450124444564993521827284640817881510513131086181267641154689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3410619285821511858020660675577850771167500747403280783811339041921 : Int) * (15052584753162253511041 : Int) * (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 : Int) = (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761 : Int) * 80127878590930450124444564993521827284640817881510513131086181267641154689 * 4311164041775729492896129 := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogP3 * (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761) (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761 : Int) * 345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 = (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761 : Int) * 345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 := rfl
  have hBridge19 : (q11EdgeS004G015082P06LogP3 * (q11EdgeS004G015082P06LogY ^ 2)) = q11EdgeS004G015082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 3 q11EdgeS004G015082P06LogP3 q11EdgeS004G015082P06LogP4 q11EdgeS004G015082P06LogP3_exact hBridge19
theorem q11EdgeS004G015082P06LogP5_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P06LogP5 := by
  have hBridge1 : q11EdgeS004G015082P06LogP5 = N3.frac (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201) (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649) := rfl
  have hBridge2 : q11EdgeS004G015082P06LogP4 = N3.frac (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761) (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881) := rfl
  have hBridge3 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt4 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge8 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge10 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge9.trans hBridge8
  have hInt11 : (345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51338635860598023427399185853200503673916199088633405115555625261669428663812323335349761 : Int) * (15052584753162253511041 : Int) * (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 : Int) = (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201 : Int) * 345444428924990663934634453294137332262310219605103805594643621984239290411549655747381388298298881 * 4311164041775729492896129 := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogP4 * (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201) (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201 : Int) * 1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 = (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201 : Int) * 1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 := rfl
  have hBridge19 : (q11EdgeS004G015082P06LogP4 * (q11EdgeS004G015082P06LogY ^ 2)) = q11EdgeS004G015082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 4 q11EdgeS004G015082P06LogP4 q11EdgeS004G015082P06LogP5 q11EdgeS004G015082P06LogP4_exact hBridge19
theorem q11EdgeS004G015082P06LogP6_exact : (q11EdgeS004G015082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P06LogP6 := by
  have hBridge1 : q11EdgeS004G015082P06LogP6 = N3.frac (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241) (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721) := rfl
  have hBridge2 : q11EdgeS004G015082P06LogP5 = N3.frac (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201) (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649) := rfl
  have hBridge3 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hInt4 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge8 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge10 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge9.trans hBridge8
  have hInt11 : (1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (772779167403386714825643207349539488317658141129318212521421142271705107755366480248987953032238067392010211201 : Int) * (15052584753162253511041 : Int) * (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 : Int) = (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241 : Int) * 1489267600413171468289487514008258527305579915678435857575449615814151220568225338026545877607186943367877392536664729931649 * 4311164041775729492896129 := rfl
  have hBridge15 : (q11EdgeS004G015082P06LogP5 * (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241) (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241 : Int) * 6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 = (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241 : Int) * 6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 := rfl
  have hBridge19 : (q11EdgeS004G015082P06LogP5 * (q11EdgeS004G015082P06LogY ^ 2)) = q11EdgeS004G015082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06LogY ^ 2) 5 q11EdgeS004G015082P06LogP5 q11EdgeS004G015082P06LogP6 q11EdgeS004G015082P06LogP5_exact hBridge19
def q11EdgeS004G015082P06LogPositive : QI := ⟨((632033267069 : Rat) / 1099511627776), ((632033267071 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P06LogPositive_exact : logPos q11EdgeS004G015082P06LogArgument q11EdgeS004G015082P06LogK = q11EdgeS004G015082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P06LogArgument q11EdgeS004G015082P06LogK q11EdgeS004G015082P06LogDown q11EdgeS004G015082P06LogUp q11EdgeS004G015082P06LogY q11EdgeS004G015082P06LogH0 q11EdgeS004G015082P06LogP6 q11EdgeS004G015082P06LogPositive
    q11EdgeS004G015082P06LogDown_exact q11EdgeS004G015082P06LogUp_exact q11EdgeS004G015082P06LogY_exact q11EdgeS004G015082P06LogH0_exact q11EdgeS004G015082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P06LogDown = N3.frac (976822652097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P06LogUp = N3.frac (488411326049) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G015082P06LogY = N3.frac (-122688975679) (2076334279873) := rfl
  have hBridge7 : q11EdgeS004G015082P06LogH0 = N3.frac (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636) (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255) := rfl
  have hBridge8 : q11EdgeS004G015082P06LogP6 = N3.frac (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241) (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (976822652097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976822652096 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2076334279873 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076334279872 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-122688975679 : Int) * 1 < (0 : Int) * 2076334279873 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122688975678 rfl
  have hBridge16 : q11EdgeS004G015082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082P06LogY) = N3.frac (122688975679) (2076334279873) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-122688975679) (2076334279873))
  have hInt18 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-122688975679 : Int) * (738047236288606085292931707287918356418304763639488642935266111506748510194756060357806313769751144316585317459888358246403636 : Int) * (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) = (-90550259422965958223315897826055362281143046696575065637081579126044370011653909842576754867889640950939955090164736842948254786421168844 : Int) * 2076334279873 * 737187462204519876803296319434087971016262058260825749499847559828004854181271542323140209415557536967099309305649041316166255 := rfl
  have hBridge22 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0) = N3.frac (-90550259422965958223315897826055362281143046696575065637081579126044370011653909842576754867889640950939955090164736842948254786421168844) (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90550259422965958223315897826055362281143046696575065637081579126044370011653909842576754867889640950939955090164736842948254786421168844 : Int) * (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) = (-181100518845931916446631795652110724562286093393150131274163158252088740023307819685153509735779281901879910180329473685896509572842337688 : Int) * 1 * 1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) = N3.frac (-181100518845931916446631795652110724562286093393150131274163158252088740023307819685153509735779281901879910180329473685896509572842337688) (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13331056337666398834104618776403846233393481358669962785824340265298712114177995855372320903690601523017686281545011796383815380390927450101700980629457306666433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122688975679 : Int) * (11632323912817639597317776190002450861955417713543512162802146940855058878067244471046273155423827325957551607841012449231286195370241 : Int) * (13331056337666398834104618776403846233393481358669962785824340265298712114177995855372320903690601523017686281545011796383815380390927450101700980629457306666433 : Int) = (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * 2076334279873 * 6420476927482890377311954727406641132840192178756817130874733735513822609810329445997603402922335393503604283082957884958365678854293101261226686721 := rfl
  have hBridge32 : ((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) = N3.frac (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639) (13331056337666398834104618776403846233393481358669962785824340265298712114177995855372320903690601523017686281545011796383815380390927450101700980629457306666433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2076334279873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-122688975679 : Int) * (-122688975679 : Int) * (4311164041775729492896129 : Int) = (15052584753162253511041 : Int) * 2076334279873 * 2076334279873 := rfl
  have hBridge37 : (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) = N3.frac (15052584753162253511041) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082P06LogY ^ 2) = (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogY) := pow_two q11EdgeS004G015082P06LogY
  have hBridge39 : (q11EdgeS004G015082P06LogY ^ 2) = N3.frac (15052584753162253511041) (4311164041775729492896129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4311164041775729492896129 - (15052584753162253511041 : Int) * 1) * (4311164041775729492896129 : Int) = (4296111457022567239385088 : Int) * 1 * 4311164041775729492896129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2)) = N3.frac (4296111457022567239385088) (4311164041775729492896129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13331056337666398834104618776403846233393481358669962785824340265298712114177995855372320903690601523017686281545011796383815380390927450101700980629457306666433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4311164041775729492896129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13284510473619608491645946586463018100665314551721918797748017463297956485251319980568073451935775653978302559205506279686570888779212255825360777801594648395776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4296111457022567239385088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * 4311164041775729492896129 * (13284510473619608491645946586463018100665314551721918797748017463297956485251319980568073451935775653978302559205506279686570888779212255825360777801594648395776 : Int) = (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * 13331056337666398834104618776403846233393481358669962785824340265298712114177995855372320903690601523017686281545011796383815380390927450101700980629457306666433 * (4296111457022567239385088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))) = N3.frac (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639) (13284510473619608491645946586463018100665314551721918797748017463297956485251319980568073451935775653978302559205506279686570888779212255825360777801594648395776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13284510473619608491645946586463018100665314551721918797748017463297956485251319980568073451935775653978302559205506279686570888779212255825360777801594648395776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * (6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 : Int) = (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * 1 * 13284510473619608491645946586463018100665314551721918797748017463297956485251319980568073451935775653978302559205506279686570888779212255825360777801594648395776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2)))) = N3.frac (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639) (6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G015082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G015082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((488411326049 : Int) * 1099511627776 - (976822652097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G015082P06LogUp - q11EdgeS004G015082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (976822652097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (976822652097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (976822652097 : Int) = (1 : Int) * 1099511627776 * (976822652097 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082P06LogUp - q11EdgeS004G015082P06LogDown) / q11EdgeS004G015082P06LogDown) = N3.frac (1) (976822652097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-181100518845931916446631795652110724562286093393150131274163158252088740023307819685153509735779281901879910180329473685896509572842337688 : Int) * 6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 - (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * 1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615) * (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 : Int) = (-43223778549263381985345997018511276593089229328780086942034969788640248124153521817357654532626296770594675862088700706375957114473531026021647467198419913474953 : Int) * 1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 * 6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) = N3.frac (-43223778549263381985345997018511276593089229328780086942034969788640248124153521817357654532626296770594675862088700706375957114473531026021647467198419913474953) (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43223778549263381985345997018511276593089229328780086942034969788640248124153521817357654532626296770594675862088700706375957114473531026021647467198419913474953 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840) * (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 : Int) = (20027117576429389957209075640857606094327068801228743143790606135697969974787599135953396799423365966162772368009551598254086001890565548866984859642120714400850712342335048903 : Int) * 365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogK : Rat) * L2.lo)) = N3.frac (20027117576429389957209075640857606094327068801228743143790606135697969974787599135953396799423365966162772368009551598254086001890565548866984859642120714400850712342335048903) (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (121774679341513077840087843709244332589432050057450922312690160080231267781470433155207339976077943494801106792717140897126899813809445678399140463181284276961280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-181100518845931916446631795652110724562286093393150131274163158252088740023307819685153509735779281901879910180329473685896509572842337688 : Int) * 6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 + (1427157905629933500917507996609575976752840830239225752650273294515550570155305183434743426849384537731501654600793322082473494269667940449368639 : Int) * 1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615) * (121774679341513077840087843709244332589432050057450922312690160080231267781470433155207339976077943494801106792717140897126899813809445678399140463181284276961280 : Int) = (-14407926183087741665992125908608725222403200758474214709847881157935818864697041702264979149685372982939240809929850080397983675736033984645759267908323494308221 : Int) * 1530647598467826183448086940684808422188582176711244403394101473058756742644818820832985368180862072721379720880820489852074885188568285615 * 6642255236809804245822973293231509050332657275860959398874008731648978242625659990284036725967887826989151279602753139843285444389606127912680388900797324197888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) = N3.frac (-14407926183087741665992125908608725222403200758474214709847881157935818864697041702264979149685372982939240809929850080397983675736033984645759267908323494308221) (121774679341513077840087843709244332589432050057450922312690160080231267781470433155207339976077943494801106792717140897126899813809445678399140463181284276961280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (121774679341513077840087843709244332589432050057450922312690160080231267781470433155207339976077943494801106792717140897126899813809445678399140463181284276961280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976822652097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14407926183087741665992125908608725222403200758474214709847881157935818864697041702264979149685372982939240809929850080397983675736033984645759267908323494308221 : Int) * 976822652097 + (1 : Int) * 121774679341513077840087843709244332589432050057450922312690160080231267781470433155207339976077943494801106792717140897126899813809445678399140463181284276961280) * (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 : Int) = (-43223778548889232812966869990153455742643930793548136968308683115518919151895624432173555169699079694950582355667589018300113810920166721389559797408641963981943 : Int) * 121774679341513077840087843709244332589432050057450922312690160080231267781470433155207339976077943494801106792717140897126899813809445678399140463181284276961280 * 976822652097 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogUp - q11EdgeS004G015082P06LogDown) / q11EdgeS004G015082P06LogDown)) = N3.frac (-43223778548889232812966869990153455742643930793548136968308683115518919151895624432173555169699079694950582355667589018300113810920166721389559797408641963981943) (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-43223778548889232812966869990153455742643930793548136968308683115518919151895624432173555169699079694950582355667589018300113810920166721389559797408641963981943 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840) * (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 : Int) = (20027117576465071602864178472353116203653008176758955829518162633585932481958845461009929961184805134626452208702962997958089013968995317174047806842057227016837290462523175737 : Int) * 365324038024539233520263531127732997768296150172352766938070480240693803344411299465622019928233830484403320378151422691380699441428337035197421389543852830883840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogUp - q11EdgeS004G015082P06LogDown) / q11EdgeS004G015082P06LogDown)) + ((q11EdgeS004G015082P06LogK : Rat) * L2.hi)) = N3.frac (20027117576465071602864178472353116203653008176758955829518162633585932481958845461009929961184805134626452208702962997958089013968995317174047806842057227016837290462523175737) (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (632033267069 : Int) * 34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 ≤ (20027117576429389957209075640857606094327068801228743143790606135697969974787599135953396799423365966162772368009551598254086001890565548866984859642120714400850712342335048903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5999854090194286454072539729576271885829332078266550044481985694076902902087764074935786729783120036082867894447037238928908808118932685625459740891347990689943376114093129728 rfl
  have hInt115 : (20027117576429389957209075640857606094327068801228743143790606135697969974787599135953396799423365966162772368009551598254086001890565548866984859642120714400850712342335048903 : Int) * 1099511627776 < ((632033267069 : Int)+1) * 34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28840161132788047064934526150982981593965756706175661768307023423115728184682417529985746847967451261028959991958089589396429502258983367688503328027247593310056623885906870271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogK : Rat) * L2.lo))) = N3.frac (632033267069) 1099511627776 := root129_rdn_cert (632033267069 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((632033267071 : Int)-1) * 34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 < (20027117576465071602864178472353116203653008176758955829518162633585932481958845461009929961184805134626452208702962997958089013968995317174047806842057227016837290462523175737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10392223163180505073360434589444339335551336445614706083492538912799391860884374381658152657937055514700172655024826804164874027134333505809632982232914915786176878713778470911 rfl
  have hInt119 : (20027117576465071602864178472353116203653008176758955829518162633585932481958845461009929961184805134626452208702962997958089013968995317174047806842057227016837290462523175737 : Int) * 1099511627776 ≤ (632033267071 : Int) * 34840015222982333519007065880559253479795088784442211812789009117192631086770181604921533577750571297111827886405126828325338310377916053313963068918595584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24447792059801828445646631291114914144243752338827505729296470204393239225885807223263380919813515782411655231380300024160464283243582547504330086685680668213823121286221529088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogUp - q11EdgeS004G015082P06LogDown) / q11EdgeS004G015082P06LogDown)) + ((q11EdgeS004G015082P06LogK : Rat) * L2.hi))) = N3.frac (632033267071) 1099511627776 := root129_rup_cert (632033267071 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082P06LogPositive.lo = N3.frac (632033267069) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G015082P06LogPositive.hi = N3.frac (632033267071) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (632033267069 : Int) * 1099511627776 = (632033267069 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogK : Rat) * L2.lo))) = q11EdgeS004G015082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (632033267071 : Int) * 1099511627776 = (632033267071 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082P06LogY * q11EdgeS004G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P06LogY) * q11EdgeS004G015082P06LogP6) / ((1 : Rat) - (q11EdgeS004G015082P06LogY ^ 2))))) + ((q11EdgeS004G015082P06LogUp - q11EdgeS004G015082P06LogDown) / q11EdgeS004G015082P06LogDown)) + ((q11EdgeS004G015082P06LogK : Rat) * L2.hi))) = q11EdgeS004G015082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082P06LogValue : QI := ⟨((632033267069 : Rat) / 1099511627776), ((632033267071 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P06LogValue_exact : logI q11EdgeS004G015082P06LogArgument = q11EdgeS004G015082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P06LogArgument q11EdgeS004G015082P06LogK q11EdgeS004G015082P06LogPositive q11EdgeS004G015082P06LogValue q11EdgeS004G015082P06LogK_exact q11EdgeS004G015082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P06LogArgument = N3.frac (53669264231082893950563716023211740401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (53669264231082893950563716023211740401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53669264231082893950563716023211740400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P06LogPositive.lo = N3.frac (632033267069) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082P06LogPositive.hi = N3.frac (632033267071) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082P06LogValue.lo = N3.frac (632033267069) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082P06LogValue.hi = N3.frac (632033267071) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (632033267069 : Int) * 1099511627776 = (632033267069 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082P06LogPositive.lo = q11EdgeS004G015082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (632033267071 : Int) * 1099511627776 = (632033267071 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082P06LogPositive.hi = q11EdgeS004G015082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P06AtanMagnitude : Rat := ((2053999642902893683 : Rat) / 1320733526562500000)
def q11EdgeS004G015082P06AtanReduced : Rat := ((1320733526562500000 : Rat) / 2053999642902893683)
def q11EdgeS004G015082P06AtanRatio : Rat := ((-879064822458681049 : Rat) / 12178199151299074732)
def q11EdgeS004G015082P06AtanDown : Rat := ((-19841644521 : Rat) / 274877906944)
def q11EdgeS004G015082P06AtanUp : Rat := ((-79366578083 : Rat) / 1099511627776)
def q11EdgeS004G015082P06AtanIndex : Nat := 3
theorem q11EdgeS004G015082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P06AtanArgument = q11EdgeS004G015082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P06AtanArgument = N3.frac (2053999642902893683) (1320733526562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (0 : Int) * 1320733526562500000 ≤ (2053999642902893683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053999642902893683 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P06AtanMagnitude = N3.frac (2053999642902893683) (1320733526562500000) := rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2053999642902893683 : Int) * 1320733526562500000 = (2053999642902893683 : Int) * 1320733526562500000 := rfl
  have hBridge11 : q11EdgeS004G015082P06AtanArgument = q11EdgeS004G015082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P06AtanMagnitude = q11EdgeS004G015082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P06AtanMagnitude = N3.frac (2053999642902893683) (1320733526562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (1 : Int) * 1320733526562500000 < (2053999642902893683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733266116340393682 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1320733526562500000 * (2053999642902893683 : Int) = (1320733526562500000 : Int) * 1 * (2053999642902893683 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P06AtanMagnitude) = N3.frac (1320733526562500000) (2053999642902893683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P06AtanReduced = N3.frac (1320733526562500000) (2053999642902893683) := rfl
  have hInt14 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1320733526562500000 : Int) * 2053999642902893683 = (1320733526562500000 : Int) * 2053999642902893683 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P06AtanMagnitude) = q11EdgeS004G015082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P06AtanIndex_exact : atIdx q11EdgeS004G015082P06AtanReduced = q11EdgeS004G015082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P06AtanReduced = N3.frac (1320733526562500000) (2053999642902893683) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2053999642902893683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053999642902893682 rfl
  have hInt12 : (1 : Int) * 2053999642902893683 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8511868569597106317 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2053999642902893683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053999642902893682 rfl
  have hInt24 : (3 : Int) * 2053999642902893683 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4403869283791318951 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2053999642902893683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2053999642902893682 rfl
  have hInt36 : (5 : Int) * 2053999642902893683 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295869997985531585 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G015082P06AtanIndex]
theorem q11EdgeS004G015082P06AtanRatio_exact : (q11EdgeS004G015082P06AtanReduced - (q11EdgeS004G015082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P06AtanReduced * ((q11EdgeS004G015082P06AtanIndex : Rat) / 4)) = q11EdgeS004G015082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P06AtanReduced = N3.frac (1320733526562500000) (2053999642902893683) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G015082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G015082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8215998571611574732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1320733526562500000 : Int) * 4 - (3 : Int) * 2053999642902893683) * (8215998571611574732 : Int) = (-879064822458681049 : Int) * 2053999642902893683 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082P06AtanReduced - ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-879064822458681049) (8215998571611574732) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1320733526562500000 : Int) * (3 : Int) * (2053999642902893683 : Int) = (990550144921875000 : Int) * 2053999642902893683 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082P06AtanReduced * ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (990550144921875000) (2053999642902893683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2053999642902893683 + (990550144921875000 : Int) * 1) * (2053999642902893683 : Int) = (3044549787824768683 : Int) * 1 * 2053999642902893683 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P06AtanReduced * ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3044549787824768683) (2053999642902893683) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8215998571611574732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2053999642902893683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12178199151299074732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3044549787824768683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-879064822458681049 : Int) * 2053999642902893683 * (12178199151299074732 : Int) = (-879064822458681049 : Int) * 8215998571611574732 * (3044549787824768683 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P06AtanReduced - ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P06AtanReduced * ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-879064822458681049) (12178199151299074732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P06AtanRatio = N3.frac (-879064822458681049) (12178199151299074732) := rfl
  have hInt35 : (12178199151299074732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12178199151299074732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-879064822458681049 : Int) * 12178199151299074732 = (-879064822458681049 : Int) * 12178199151299074732 := rfl
  have hBridge38 : ((q11EdgeS004G015082P06AtanReduced - ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P06AtanReduced * ((q11EdgeS004G015082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P06AtanDown_exact : rdn q11EdgeS004G015082P06AtanRatio = q11EdgeS004G015082P06AtanDown := by
  have hBridge1 : q11EdgeS004G015082P06AtanRatio = N3.frac (-879064822458681049) (12178199151299074732) := rfl
  have hInt2 : 0 < (12178199151299074732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79366578084 : Int) * 12178199151299074732 ≤ (-879064822458681049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1915702066236156464 rfl
  have hInt4 : (-879064822458681049 : Int) * 1099511627776 < ((-79366578084 : Int)+1) * 12178199151299074732 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10262497085062918267 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P06AtanRatio) = N3.frac (-79366578084) 1099511627776 := root129_rdn_cert (-79366578084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79366578084 : Int) * 274877906944 = (-19841644521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P06AtanRatio) = q11EdgeS004G015082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P06AtanUp_exact : rup q11EdgeS004G015082P06AtanRatio = q11EdgeS004G015082P06AtanUp := by
  have hBridge1 : q11EdgeS004G015082P06AtanRatio = N3.frac (-879064822458681049) (12178199151299074732) := rfl
  have hInt2 : 0 < (12178199151299074732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79366578083 : Int)-1) * 12178199151299074732 < (-879064822458681049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915702066236156463 rfl
  have hInt4 : (-879064822458681049 : Int) * 1099511627776 ≤ (-79366578083 : Int) * 12178199151299074732 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10262497085062918268 rfl
  have hBridge5 : (rup q11EdgeS004G015082P06AtanRatio) = N3.frac (-79366578083) 1099511627776 := root129_rup_cert (-79366578083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P06AtanUp = N3.frac (-79366578083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79366578083 : Int) * 1099511627776 = (-79366578083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P06AtanRatio) = q11EdgeS004G015082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P06AtanH0 : Rat := ((946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G015082P06AtanH1 : Rat := ((12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G015082P06AtanH2 : Rat := ((33091536363705188193042434015832705360486020354863201470958897314946637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G015082P06AtanH3 : Rat := ((62545486105252329457177148846590197566910366695 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G015082P06AtanH4 : Rat := ((827593283269377993735527 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G015082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P06AtanP1 : Rat := ((393690857297729319441 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G015082P06AtanP2 : Rat := ((154992491119821070938150849528801020552481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G015082P06AtanP3 : Rat := ((61019126703673056003867965382379155796986781744013421954083121 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G015082P06AtanP4 : Rat := ((24022672303527813532340503245235470941569337511333583195723517750083432966475255361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G015082P06AtanP5 : Rat := ((9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G015082P06AtanP6 : Rat := ((3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G015082P06AtanH6_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 6 0 = q11EdgeS004G015082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P06AtanH5_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 5 1 = q11EdgeS004G015082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-393690857297729319441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH6)) = q11EdgeS004G015082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P06AtanDown ^ 2) 5 0 q11EdgeS004G015082P06AtanH6 q11EdgeS004G015082P06AtanH5 q11EdgeS004G015082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00bd62a3e35eb27e : q11EdgeS004G015082P06AtanH4 = N3.frac (827593283269377993735527) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanH4_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 4 2 = q11EdgeS004G015082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH4 = N3.frac (827593283269377993735527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_00bd62a3e35eb27e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-393690857297729319441 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-393690857297729319441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH5) = N3.frac (-393690857297729319441) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-393690857297729319441 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827593283269377993735527 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH5)) = N3.frac (827593283269377993735527) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827593283269377993735527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827593283269377993735527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH5)) = q11EdgeS004G015082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P06AtanDown ^ 2) 4 1 q11EdgeS004G015082P06AtanH5 q11EdgeS004G015082P06AtanH4 q11EdgeS004G015082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f961e32ff5daeb17 : q11EdgeS004G015082P06AtanH3 = N3.frac (62545486105252329457177148846590197566910366695) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanH3_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 3 3 = q11EdgeS004G015082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH3 = N3.frac (62545486105252329457177148846590197566910366695) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f961e32ff5daeb17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P06AtanH4 = N3.frac (827593283269377993735527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_00bd62a3e35eb27e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-393690857297729319441 : Int) * (827593283269377993735527 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-36201767687129329912490544169655490561497823 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH4) = N3.frac (-36201767687129329912490544169655490561497823) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-36201767687129329912490544169655490561497823 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62545486105252329457177148846590197566910366695 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH4)) = N3.frac (62545486105252329457177148846590197566910366695) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62545486105252329457177148846590197566910366695 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62545486105252329457177148846590197566910366695 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH4)) = q11EdgeS004G015082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P06AtanDown ^ 2) 3 2 q11EdgeS004G015082P06AtanH4 q11EdgeS004G015082P06AtanH3 q11EdgeS004G015082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c28288d0f0f182f3 : q11EdgeS004G015082P06AtanH2 = N3.frac (33091536363705188193042434015832705360486020354863201470958897314946637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanH2_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 2 4 = q11EdgeS004G015082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH2 = N3.frac (33091536363705188193042434015832705360486020354863201470958897314946637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c28288d0f0f182f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P06AtanH3 = N3.frac (62545486105252329457177148846590197566910366695) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f961e32ff5daeb17
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-393690857297729319441 : Int) * (62545486105252329457177148846590197566910366695 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-24623586044880006797465714275095925886988314741356765152150102417495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH3) = N3.frac (-24623586044880006797465714275095925886988314741356765152150102417495) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-24623586044880006797465714275095925886988314741356765152150102417495 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33091536363705188193042434015832705360486020354863201470958897314946637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH3)) = N3.frac (33091536363705188193042434015832705360486020354863201470958897314946637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33091536363705188193042434015832705360486020354863201470958897314946637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33091536363705188193042434015832705360486020354863201470958897314946637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH3)) = q11EdgeS004G015082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P06AtanDown ^ 2) 2 3 q11EdgeS004G015082P06AtanH3 q11EdgeS004G015082P06AtanH2 q11EdgeS004G015082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ada09e0afd56d97 : q11EdgeS004G015082P06AtanH1 = N3.frac (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanH1_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 1 5 = q11EdgeS004G015082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH1 = N3.frac (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7ada09e0afd56d97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P06AtanH2 = N3.frac (33091536363705188193042434015832705360486020354863201470958897314946637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c28288d0f0f182f3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-393690857297729319441 : Int) * (33091536363705188193042434015832705360486020354863201470958897314946637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-13027835320326079835888206818934481752766255275912913318113363184299403053060773471241669917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH2) = N3.frac (-13027835320326079835888206818934481752766255275912913318113363184299403053060773471241669917) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-13027835320326079835888206818934481752766255275912913318113363184299403053060773471241669917 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH2)) = N3.frac (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH2)) = q11EdgeS004G015082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P06AtanDown ^ 2) 1 4 q11EdgeS004G015082P06AtanH2 q11EdgeS004G015082P06AtanH1 q11EdgeS004G015082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c6a836184501e6e3 : q11EdgeS004G015082P06AtanH0 = N3.frac (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanH0_exact : hsum (-q11EdgeS004G015082P06AtanDown ^ 2) 0 6 = q11EdgeS004G015082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge8 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (-393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P06AtanH0 = N3.frac (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c6a836184501e6e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P06AtanH1 = N3.frac (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7ada09e0afd56d97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-393690857297729319441 : Int) * (12509058108259456051905960820144966026818746539154428563964285078470090597382971789676002826409 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1641567270209259129616234983359368341749042748930767399351833595295179916531451825372271543881906517969648010639123 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH1) = N3.frac (-1641567270209259129616234983359368341749042748930767399351833595295179916531451825372271543881906517969648010639123) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1641567270209259129616234983359368341749042748930767399351833595295179916531451825372271543881906517969648010639123 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH1)) = N3.frac (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P06AtanDown ^ 2)) * q11EdgeS004G015082P06AtanH1)) = q11EdgeS004G015082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P06AtanDown ^ 2) 0 5 q11EdgeS004G015082P06AtanH1 q11EdgeS004G015082P06AtanH0 q11EdgeS004G015082P06AtanH1_exact hBridge33
theorem q11EdgeS004G015082P06AtanP0_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6916fa2206233d03 : q11EdgeS004G015082P06AtanP1 = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanP1_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP1 = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6916fa2206233d03
  have hBridge2 : q11EdgeS004G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge10 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (393690857297729319441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06AtanP0 * (q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393690857297729319441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (393690857297729319441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P06AtanP0 * (q11EdgeS004G015082P06AtanDown ^ 2)) = q11EdgeS004G015082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06AtanDown ^ 2) 0 q11EdgeS004G015082P06AtanP0 q11EdgeS004G015082P06AtanP1 q11EdgeS004G015082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d28d48471ece4a5 : q11EdgeS004G015082P06AtanP2 = N3.frac (154992491119821070938150849528801020552481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanP2_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP2 = N3.frac (154992491119821070938150849528801020552481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3d28d48471ece4a5
  have hBridge2 : q11EdgeS004G015082P06AtanP1 = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6916fa2206233d03
  have hBridge3 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge10 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393690857297729319441 : Int) * (393690857297729319441 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (154992491119821070938150849528801020552481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06AtanP1 * (q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (154992491119821070938150849528801020552481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154992491119821070938150849528801020552481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (154992491119821070938150849528801020552481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P06AtanP1 * (q11EdgeS004G015082P06AtanDown ^ 2)) = q11EdgeS004G015082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06AtanDown ^ 2) 1 q11EdgeS004G015082P06AtanP1 q11EdgeS004G015082P06AtanP2 q11EdgeS004G015082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87cb82beb2dd1f5f : q11EdgeS004G015082P06AtanP3 = N3.frac (61019126703673056003867965382379155796986781744013421954083121) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanP3_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP3 = N3.frac (61019126703673056003867965382379155796986781744013421954083121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_87cb82beb2dd1f5f
  have hBridge2 : q11EdgeS004G015082P06AtanP2 = N3.frac (154992491119821070938150849528801020552481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3d28d48471ece4a5
  have hBridge3 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge10 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154992491119821070938150849528801020552481 : Int) * (393690857297729319441 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (61019126703673056003867965382379155796986781744013421954083121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06AtanP2 * (q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (61019126703673056003867965382379155796986781744013421954083121) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61019126703673056003867965382379155796986781744013421954083121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (61019126703673056003867965382379155796986781744013421954083121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P06AtanP2 * (q11EdgeS004G015082P06AtanDown ^ 2)) = q11EdgeS004G015082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06AtanDown ^ 2) 2 q11EdgeS004G015082P06AtanP2 q11EdgeS004G015082P06AtanP3 q11EdgeS004G015082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2f05bd08890773b : q11EdgeS004G015082P06AtanP4 = N3.frac (24022672303527813532340503245235470941569337511333583195723517750083432966475255361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanP4_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP4 = N3.frac (24022672303527813532340503245235470941569337511333583195723517750083432966475255361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b2f05bd08890773b
  have hBridge2 : q11EdgeS004G015082P06AtanP3 = N3.frac (61019126703673056003867965382379155796986781744013421954083121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_87cb82beb2dd1f5f
  have hBridge3 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge10 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61019126703673056003867965382379155796986781744013421954083121 : Int) * (393690857297729319441 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (24022672303527813532340503245235470941569337511333583195723517750083432966475255361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06AtanP3 * (q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (24022672303527813532340503245235470941569337511333583195723517750083432966475255361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24022672303527813532340503245235470941569337511333583195723517750083432966475255361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (24022672303527813532340503245235470941569337511333583195723517750083432966475255361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P06AtanP3 * (q11EdgeS004G015082P06AtanDown ^ 2)) = q11EdgeS004G015082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06AtanDown ^ 2) 3 q11EdgeS004G015082P06AtanP3 q11EdgeS004G015082P06AtanP4 q11EdgeS004G015082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_363ab97d2bef466f : q11EdgeS004G015082P06AtanP5 = N3.frac (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanP5_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP5 = N3.frac (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_363ab97d2bef466f
  have hBridge2 : q11EdgeS004G015082P06AtanP4 = N3.frac (24022672303527813532340503245235470941569337511333583195723517750083432966475255361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b2f05bd08890773b
  have hBridge3 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge10 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24022672303527813532340503245235470941569337511333583195723517750083432966475255361 : Int) * (393690857297729319441 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06AtanP4 * (q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P06AtanP4 * (q11EdgeS004G015082P06AtanDown ^ 2)) = q11EdgeS004G015082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06AtanDown ^ 2) 4 q11EdgeS004G015082P06AtanP4 q11EdgeS004G015082P06AtanP5 q11EdgeS004G015082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd87577b82aa468c : q11EdgeS004G015082P06AtanP6 = N3.frac (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanP6_exact : (q11EdgeS004G015082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P06AtanP6 = N3.frac (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cd87577b82aa468c
  have hBridge2 : q11EdgeS004G015082P06AtanP5 = N3.frac (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_363ab97d2bef466f
  have hBridge3 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19841644521 : Int) * (-19841644521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (393690857297729319441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P06AtanDown ^ 2) = (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanDown) := pow_two q11EdgeS004G015082P06AtanDown
  have hBridge10 : (q11EdgeS004G015082P06AtanDown ^ 2) = N3.frac (393690857297729319441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9457506453758282908966825644826521996868438098985735914967770787275775387404519570443555924197216773201 : Int) * (393690857297729319441 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P06AtanP5 * (q11EdgeS004G015082P06AtanDown ^ 2)) = N3.frac (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P06AtanP5 * (q11EdgeS004G015082P06AtanDown ^ 2)) = q11EdgeS004G015082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P06AtanDown ^ 2) 5 q11EdgeS004G015082P06AtanP5 q11EdgeS004G015082P06AtanP6 q11EdgeS004G015082P06AtanP5_exact hBridge19
def q11EdgeS004G015082P06AtanSeries : QI := ⟨((-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521 : Rat) / (5005 * 2 ^ 494)), ((-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G015082P06AtanShifted : QI := ⟨((13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759 : Rat) / (477313995361328125 * 2 ^ 494)), ((13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G015082P06AtanPositive : QI := ⟨((24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759 : Rat) / (477313995361328125 * 2 ^ 494)), ((24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G015082P06AtanValue : QI := ⟨((549400518335 : Rat) / 549755813888), ((8584383099 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_9772bfaa4a1e8cbc : q11EdgeS004G015082P06AtanSeries.lo = N3.frac (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4a33c2590268821 : q11EdgeS004G015082P06AtanSeries.hi = N3.frac (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanSeries_exact : atser q11EdgeS004G015082P06AtanRatio = q11EdgeS004G015082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P06AtanRatio q11EdgeS004G015082P06AtanDown q11EdgeS004G015082P06AtanUp q11EdgeS004G015082P06AtanH0 q11EdgeS004G015082P06AtanP6 q11EdgeS004G015082P06AtanSeries
    q11EdgeS004G015082P06AtanDown_exact q11EdgeS004G015082P06AtanUp_exact q11EdgeS004G015082P06AtanH0_exact q11EdgeS004G015082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P06AtanDown = N3.frac (-19841644521) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G015082P06AtanUp = N3.frac (-79366578083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P06AtanH0 = N3.frac (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c6a836184501e6e3
  have hBridge7 : q11EdgeS004G015082P06AtanP6 = N3.frac (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cd87577b82aa468c
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19841644521 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19841644520 rfl
  have hBridge11 : q11EdgeS004G015082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-19841644521 : Int) * (946469206830532896915848167426346338842982183446644043048153976444367500210120178511783510214286376088939838006118637 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-18779505552004258829600596589282855505152266919484721672583692485881747471854597388719871219381442810050058545472731418307037877 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanH0) = N3.frac (-18779505552004258829600596589282855505152266919484721672583692485881747471854597388719871219381442810050058545472731418307037877) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082P06AtanDown) = N3.frac (19841644521) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19841644521) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19841644521 : Int) * (3723333823678906229365921479884765816956793088075801611562999754952070549551289703838721137000354872271537457408483777100641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) = N3.frac (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) / (13 : Rat)) = N3.frac (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-18779505552004258829600596589282855505152266919484721672583692485881747471854597388719871219381442810050058545472731418307037877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanH0) - (((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) / (13 : Rat))) = N3.frac (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-18779505552004258829600596589282855505152266919484721672583692485881747471854597388719871219381442810050058545472731418307037877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (73877066162452549849171105235471775383388842469749899478751964334169093237109806360655273915609981626462206016035312994826318763237961 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18446211177399031560233092185180128517731698358386806705935493815467845537278515677381511228390431047091242232683338015818259457358541565564837835370551 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanH0) + (((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) / (13 : Rat))) = N3.frac (-18446211177399031560233092185180128517731698358386806705935493815467845537278515677381511228390431047091242232683338015818259457358541565564837835370551) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79366578083 : Int) * 274877906944 - (-19841644521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G015082P06AtanUp - q11EdgeS004G015082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-18446211177399031560233092185180128517731698358386806705935493815467845537278515677381511228390431047091242232683338015818259457358541565564837835370551 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanH0) + (((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P06AtanUp - q11EdgeS004G015082P06AtanDown)) = N3.frac (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082P06AtanSeries.lo = N3.frac (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9772bfaa4a1e8cbc
  have hBridge53 : q11EdgeS004G015082P06AtanSeries.hi = N3.frac (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4a33c2590268821
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanH0) - (((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) / (13 : Rat))) = q11EdgeS004G015082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082P06AtanDown * q11EdgeS004G015082P06AtanH0) + (((-q11EdgeS004G015082P06AtanDown) * q11EdgeS004G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P06AtanUp - q11EdgeS004G015082P06AtanDown)) = q11EdgeS004G015082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e2837397fa503e7a : q11EdgeS004G015082P06AtanShifted.lo = N3.frac (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ded67ec1928b4db : q11EdgeS004G015082P06AtanShifted.hi = N3.frac (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanShifted_exact : atanS q11EdgeS004G015082P06AtanReduced = q11EdgeS004G015082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P06AtanReduced q11EdgeS004G015082P06AtanRatio q11EdgeS004G015082P06AtanIndex q11EdgeS004G015082P06AtanSeries q11EdgeS004G015082P06AtanShifted
    q11EdgeS004G015082P06AtanIndex_exact q11EdgeS004G015082P06AtanRatio_exact q11EdgeS004G015082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P06AtanSeries.lo = N3.frac (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9772bfaa4a1e8cbc
  have hBridge9 : q11EdgeS004G015082P06AtanSeries.hi = N3.frac (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4a33c2590268821
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-18446211177399088445574037273643512379482729671653851915344195522890444176291052987583303802941328751652157252369190391716891804549547581830285528600521 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G015082P06AtanSeries.lo) = N3.frac (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-18446211177166210580066723385999369115589012745942648305280132094398478596676973300613027605590585529726609487362914564897340275242871761971159988760631 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G015082P06AtanSeries.hi) = N3.frac (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P06AtanShifted.lo = N3.frac (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2837397fa503e7a
  have hBridge21 : q11EdgeS004G015082P06AtanShifted.hi = N3.frac (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ded67ec1928b4db
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G015082P06AtanSeries.lo) = q11EdgeS004G015082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G015082P06AtanSeries.hi) = q11EdgeS004G015082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9bdcb4b2b707def4 : q11EdgeS004G015082P06AtanPositive.lo = N3.frac (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1705f6e1f75172d3 : q11EdgeS004G015082P06AtanPositive.hi = N3.frac (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P06AtanPositive_exact : atanP q11EdgeS004G015082P06AtanMagnitude = q11EdgeS004G015082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P06AtanMagnitude q11EdgeS004G015082P06AtanReduced q11EdgeS004G015082P06AtanShifted q11EdgeS004G015082P06AtanPositive
    q11EdgeS004G015082P06AtanReduced_exact q11EdgeS004G015082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P06AtanMagnitude = N3.frac (2053999642902893683) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (1 : Int) * 1320733526562500000 < (2053999642902893683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733266116340393682 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P06AtanShifted.lo = N3.frac (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2837397fa503e7a
  have hBridge24 : q11EdgeS004G015082P06AtanShifted.hi = N3.frac (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ded67ec1928b4db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (13950656452124250669098243626226818472022795577894418045127200341160321605534633020934118180365579913472740084663270592510479172071411348801858988695689301918212033401 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P06AtanShifted.hi) = N3.frac (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (13950656452102041705154447157251057894480291062130093432508300469954140352985543569407388676672218389203120763179162616516441356545751891019374148960114108167008154759 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P06AtanShifted.lo) = N3.frac (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P06AtanPositive.lo = N3.frac (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bdcb4b2b707def4
  have hBridge46 : q11EdgeS004G015082P06AtanPositive.hi = N3.frac (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1705f6e1f75172d3
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P06AtanShifted.hi) = q11EdgeS004G015082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P06AtanShifted.lo) = q11EdgeS004G015082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P06AtanValue_exact : atanI q11EdgeS004G015082P06AtanArgument = q11EdgeS004G015082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P06AtanArgument q11EdgeS004G015082P06AtanMagnitude q11EdgeS004G015082P06AtanPositive q11EdgeS004G015082P06AtanValue
    q11EdgeS004G015082P06AtanMagnitude_exact q11EdgeS004G015082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P06AtanArgument = N3.frac (2053999642902893683) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (0 : Int) * 1320733526562500000 ≤ (2053999642902893683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053999642902893683 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P06AtanPositive.lo = N3.frac (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bdcb4b2b707def4
  have hBridge10 : q11EdgeS004G015082P06AtanPositive.hi = N3.frac (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1705f6e1f75172d3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1098801036670 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19005912558141803489803171739912936298445036042113142416380351689434274490493247213415542888369076284623984019847568036880341265945329500999857320986115145920082345984 rfl
  have hInt13 : (24397271572638778697588644624590040761570868349574448988407019067326324732412784696258793172513704825171682383545090566937066991228818252606357322140875769001455514759 : Int) * 1099511627776 < ((1098801036670 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5407136651751229507173225346203934576979547870446514786822899221386015435745701112681538433244638271086850027437807193731716731359104667684490071013884854079917654015 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P06AtanPositive.lo) = N3.frac (1098801036670) 1099511627776 := root129_rdn_cert (1098801036670 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1098801036672 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19011877579523076052331767721941065610924179475489164809572059992770726810694561807887200319479793122416062084288661926232044159956429178967861791182676137781164507135 rfl
  have hInt17 : (24397271572660987661654506339615266504098254850769357955403041858095304270977890402339624125838261091071787111637267115709658976990904586541902451862973133596081130361 : Int) * 1099511627776 ≤ (1098801036672 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5401171630369956944644629364175805264500404437070492393631190918049563115544386518209881002133921433294771962996713304380013837348004989716485600817323862218835492864 rfl
  have hBridge18 : (rup q11EdgeS004G015082P06AtanPositive.hi) = N3.frac (1098801036672) 1099511627776 := root129_rup_cert (1098801036672 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P06AtanValue.lo = N3.frac (549400518335) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G015082P06AtanValue.hi = N3.frac (8584383099) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1098801036670 : Int) * 549755813888 = (549400518335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P06AtanPositive.lo) = q11EdgeS004G015082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1098801036672 : Int) * 8589934592 = (8584383099 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P06AtanPositive.hi) = q11EdgeS004G015082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P06 : EV := ⟨⟨((-86286879449 : Rat) / 1099511627776), ((-86286879445 : Rat) / 1099511627776)⟩, ⟨((632033267069 : Rat) / 2199023255552), ((632033267071 : Rat) / 2199023255552)⟩, ⟨((549400518335 : Rat) / 549755813888), ((8584383099 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS004G015082P06AtU_exact : edge q11EdgeS004G015082P06U q11EdgeS004G015082Y = q11EdgeS004G015082P06 := by
  refine q11Edge082_exact q11EdgeS004G015082P06U q11EdgeS004G015082Y q11EdgeS004G015082P06LogArgument q11EdgeS004G015082P06AtanArgument q11EdgeS004G015082P06LogValue q11EdgeS004G015082P06AtanValue q11EdgeS004G015082P06
    q11EdgeS004G015082P06LogArgument_exact q11EdgeS004G015082P06AtanArgument_exact q11EdgeS004G015082P06LogValue_exact q11EdgeS004G015082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P06U = N3.frac (6161998928708681049) (5495913327066005000) := rfl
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
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (6161998928708681049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6161998928708681049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P06LogValue.lo = N3.frac (632033267069) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082P06LogValue.hi = N3.frac (632033267071) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (632033267069 : Int) * (2199023255552 : Int) = (632033267069 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) = N3.frac (632033267069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (632033267071 : Int) * (2199023255552 : Int) = (632033267071 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) = N3.frac (632033267071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P06AtanValue.lo = N3.frac (549400518335) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G015082P06AtanValue.hi = N3.frac (8584383099) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((632033267069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1566989988483 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1566989988483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6161998928708681049 : Int) * (-1566989988483 : Int) * (12085641216716310071486709760000 : Int) = (-9655790630329474455034630358667 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) - (1 : Rat))) = N3.frac (-9655790630329474455034630358667) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (549400518335 : Int) * (151070515208953875893583872 : Int) = (108841752611377498616015625 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.lo) = N3.frac (108841752611377498616015625) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9655790630329474455034630358667 : Int) * 151070515208953875893583872 + (108841752611377498616015625 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (-948450421419274565753380358667 : Int) * 12085641216716310071486709760000 * 151070515208953875893583872 := rfl
  have hBridge57 : ((q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.lo)) = N3.frac (-948450421419274565753380358667) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((632033267071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1566989988481 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1566989988481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6161998928708681049 : Int) * (-1566989988481 : Int) * (12085641216716310071486709760000 : Int) = (-9655790630317150457177212996569 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) - (1 : Rat))) = N3.frac (-9655790630317150457177212996569) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2360476800139904310837248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (8584383099 : Int) * (2360476800139904310837248 : Int) = (1700652384555868885078125 : Int) * 1099182665413201 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.hi) = N3.frac (1700652384555868885078125) (2360476800139904310837248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2360476800139904310837248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9655790630317150457177212996569 : Int) * 2360476800139904310837248 + (1700652384555868885078125 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (-948450421391101765577212996569 : Int) * 12085641216716310071486709760000 * 2360476800139904310837248 := rfl
  have hBridge77 : ((q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.hi)) = N3.frac (-948450421391101765577212996569) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-86286879449 : Int) * 12085641216716310071486709760000 ≤ (-948450421419274565753380358667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11126176797903515334351842705408 rfl
  have hInt80 : (-948450421419274565753380358667 : Int) * 1099511627776 < ((-86286879449 : Int)+1) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959464418812794737134867054591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.lo))) = N3.frac (-86286879449) 1099511627776 := root129_rdn_cert (-86286879449 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-86286879445 : Int)-1) * 12085641216716310071486709760000 < (-948450421391101765577212996569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5845574528460340981267699859455 rfl
  have hInt84 : (-948450421391101765577212996569 : Int) * 1099511627776 ≤ (-86286879445 : Int) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6240066688255969090219009900544 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.hi))) = N3.frac (-86286879445) 1099511627776 := root129_rup_cert (-86286879445 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P06.g.lo = N3.frac (-86286879449) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-86286879449 : Int) * 1099511627776 = (-86286879449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.lo))) = q11EdgeS004G015082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P06.g.hi = N3.frac (-86286879445) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-86286879445 : Int) * 1099511627776 = (-86286879445 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P06AtanValue.hi))) = q11EdgeS004G015082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P06.l.lo = N3.frac (632033267069) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (632033267069 : Int) * 2199023255552 = (632033267069 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.lo) = q11EdgeS004G015082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P06.l.hi = N3.frac (632033267071) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (632033267071 : Int) * 2199023255552 = (632033267071 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P06LogValue.hi) = q11EdgeS004G015082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P06.a.lo = N3.frac (549400518335) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (549400518335 : Int) * 549755813888 = (549400518335 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G015082P06AtanValue.lo = q11EdgeS004G015082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P06.a.hi = N3.frac (8584383099) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (8584383099 : Int) * 8589934592 = (8584383099 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS004G015082P06AtanValue.hi = q11EdgeS004G015082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P06_exact : edge (q11EdgeS004G015082X - pinnedEdge 6) q11EdgeS004G015082Y = q11EdgeS004G015082P06 := by
  rw [q11EdgeS004G015082P06U_exact]
  exact q11EdgeS004G015082P06AtU_exact

end Li2Lean.P0.Q11Data
end
