/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082P06U : Rat := ((109411278477147193449 : Rat) / 78528165991004005000)
def q11EdgeS002G013082P06LogArgument : Rat := ((12136003074677610703632642360257428515601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082P06AtanArgument : Rat := ((109411278477147193449 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082P06U_exact : q11EdgeS002G013082X - pinnedEdge 6 = q11EdgeS002G013082P06U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (32 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (109411278477147193449 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 6) = N3.frac (109411278477147193449) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P06U = N3.frac (109411278477147193449) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109411278477147193449 : Int) * 78528165991004005000 = (109411278477147193449 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 6) = q11EdgeS002G013082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P06LogArgument_exact : q11EdgeS002G013082P06U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P06LogArgument := by
  have hBridge1 : q11EdgeS002G013082P06U = N3.frac (109411278477147193449) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109411278477147193449 : Int) * (109411278477147193449 : Int) * (6166672853910678022690587926040025000000 : Int) = (11970827858003852686406079860257428515601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082P06U * q11EdgeS002G013082P06U) = N3.frac (11970827858003852686406079860257428515601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06U ^ 2) = (q11EdgeS002G013082P06U * q11EdgeS002G013082P06U) := pow_two q11EdgeS002G013082P06U
  have hBridge8 : (q11EdgeS002G013082P06U ^ 2) = N3.frac (11970827858003852686406079860257428515601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11970827858003852686406079860257428515601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (12136003074677610703632642360257428515601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P06U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (12136003074677610703632642360257428515601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P06LogArgument = N3.frac (12136003074677610703632642360257428515601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12136003074677610703632642360257428515601 : Int) * 6166672853910678022690587926040025000000 = (12136003074677610703632642360257428515601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P06U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P06AtanArgument_exact : q11EdgeS002G013082P06U / q11EdgeS002G013082Y = q11EdgeS002G013082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P06U = N3.frac (109411278477147193449) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109411278477147193449 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (109411278477147193449 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P06U / q11EdgeS002G013082Y) = N3.frac (109411278477147193449) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P06AtanArgument = N3.frac (109411278477147193449) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109411278477147193449 : Int) * 12852051068750000000 = (109411278477147193449 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P06U / q11EdgeS002G013082Y) = q11EdgeS002G013082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P06LogK : Int := 1
def q11EdgeS002G013082P06LogDown : Rat := ((270479657577 : Rat) / 274877906944)
def q11EdgeS002G013082P06LogUp : Rat := ((1081918630309 : Rat) / 1099511627776)
def q11EdgeS002G013082P06LogY : Rat := ((-4398249367 : Rat) / 545357564521)
theorem q11EdgeS002G013082P06LogK_exact : logRed q11EdgeS002G013082P06LogArgument = q11EdgeS002G013082P06LogK := by
  have hBridge1 : q11EdgeS002G013082P06LogArgument = N3.frac (12136003074677610703632642360257428515601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2438379318261425618846314117911726155599 : Int) * 12136003074677610703632642360257428515601 + (4798726899365949297807659985701108895077 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P06LogArgument.num = (12136003074677610703632642360257428515601 : Int) ∧ q11EdgeS002G013082P06LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (-2438379318261425618846314117911726155599) (4798726899365949297807659985701108895077) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12136003074677610703632642360257428515601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12136003074677610703632642360257428515601 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12136003074677610703632642360257428515601 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12333345707821356045381175852080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12136003074677610703632642360257428515601 : Int) * 1 * (12333345707821356045381175852080050000000 : Int) = (12136003074677610703632642360257428515601 : Int) * 6166672853910678022690587926040025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P06LogArgument / pow2z (1 : Int)) = N3.frac (12136003074677610703632642360257428515601) (12333345707821356045381175852080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12333345707821356045381175852080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12333345707821356045381175852080049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12136003074677610703632642360257428515601 : Int) * 3 ≤ (4 : Int) * 12333345707821356045381175852080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12925373607252592070626776327547914453197 rfl
  have hBridge42 : (q11EdgeS002G013082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12333345707821356045381175852080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12333345707821356045381175852080049999999 rfl
  have hInt45 : (2 : Int) * 12333345707821356045381175852080050000000 ≤ (12136003074677610703632642360257428515601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11741317808390120020135575376612185546803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12136003074677610703632642360257428515601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G013082P06LogDown_exact : rdn (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK) = q11EdgeS002G013082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogArgument = N3.frac (12136003074677610703632642360257428515601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12333345707821356045381175852080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12136003074677610703632642360257428515601 : Int) * 1 * (12333345707821356045381175852080050000000 : Int) = (12136003074677610703632642360257428515601 : Int) * 6166672853910678022690587926040025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK) = N3.frac (12136003074677610703632642360257428515601) (12333345707821356045381175852080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12333345707821356045381175852080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081918630308 : Int) * 12333345707821356045381175852080050000000 ≤ (12136003074677610703632642360257428515601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12188335803570050205763328812259520933376 rfl
  have hInt18 : (12136003074677610703632642360257428515601 : Int) * 1099511627776 < ((1081918630308 : Int)+1) * 12333345707821356045381175852080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145009904251305839617847039820529066623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK)) = N3.frac (1081918630308) 1099511627776 := root129_rdn_cert (1081918630308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P06LogDown = N3.frac (270479657577) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081918630308 : Int) * 274877906944 = (270479657577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK)) = q11EdgeS002G013082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P06LogUp_exact : rup (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK) = q11EdgeS002G013082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogArgument = N3.frac (12136003074677610703632642360257428515601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12333345707821356045381175852080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12136003074677610703632642360257428515601 : Int) * 1 * (12333345707821356045381175852080050000000 : Int) = (12136003074677610703632642360257428515601 : Int) * 6166672853910678022690587926040025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK) = N3.frac (12136003074677610703632642360257428515601) (12333345707821356045381175852080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12333345707821356045381175852080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081918630309 : Int)-1) * 12333345707821356045381175852080050000000 < (12136003074677610703632642360257428515601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12188335803570050205763328812259520933375 rfl
  have hInt18 : (12136003074677610703632642360257428515601 : Int) * 1099511627776 ≤ (1081918630309 : Int) * 12333345707821356045381175852080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145009904251305839617847039820529066624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK)) = N3.frac (1081918630309) 1099511627776 := root129_rup_cert (1081918630309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P06LogUp = N3.frac (1081918630309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081918630309 : Int) * 1099511627776 = (1081918630309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P06LogArgument / pow2z q11EdgeS002G013082P06LogK)) = q11EdgeS002G013082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P06LogY_exact : logCoordinate q11EdgeS002G013082P06LogDown = q11EdgeS002G013082P06LogY := by
  have hBridge1 : q11EdgeS002G013082P06LogDown = N3.frac (270479657577) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((270479657577 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4398249367 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P06LogDown - (1 : Rat)) = N3.frac (-4398249367) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((270479657577 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (545357564521 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P06LogDown + (1 : Rat)) = N3.frac (545357564521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4398249367 : Int) * 274877906944 * (545357564521 : Int) = (-4398249367 : Int) * 274877906944 * (545357564521 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P06LogDown - (1 : Rat)) / (q11EdgeS002G013082P06LogDown + (1 : Rat))) = N3.frac (-4398249367) (545357564521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P06LogDown = ((q11EdgeS002G013082P06LogDown - (1 : Rat)) / (q11EdgeS002G013082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P06LogDown = N3.frac (-4398249367) (545357564521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt23 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4398249367 : Int) * 545357564521 = (-4398249367 : Int) * 545357564521 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P06LogDown = q11EdgeS002G013082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P06LogH0 : Rat := ((1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164 : Rat) / 1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495)
def q11EdgeS002G013082P06LogH1 : Rat := ((1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821 : Rat) / 3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695)
def q11EdgeS002G013082P06LogH2 : Rat := ((2604614302474350668147508890491688476473584494495426658430059525325337504 : Rat) / 13022466472217707104547994915021780729285009482382254652600328673393544895)
def q11EdgeS002G013082P06LogH3 : Rat := ((1251078300748345934272978353561339844983361892345 : Rat) / 8757105072095165899690939125859722043128462215619)
def q11EdgeS002G013082P06LogH4 : Rat := ((3271737706360492300660052 : Rat) / 29444072444847391117984659)
def q11EdgeS002G013082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P06LogP1 : Rat := ((19344597494315900689 : Rat) / 297414873180276677959441)
def q11EdgeS002G013082P06LogP2 : Rat := ((374213452217093023389664339977310674721 : Rat) / 88455606788840059592837768948078000435641032481)
def q11EdgeS002G013082P06LogP3 : Rat := ((7239008610098080731617032440292136175544868435685418782769 : Rat) / 26308013075187287079894939222266223695525271681580312429495613481603121)
def q11EdgeS002G013082P06LogP4 : Rat := ((140035707820234563422655448372887406721375643204656301246741103761616268427841 : Rat) / 7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361)
def q11EdgeS002G013082P06LogP5 : Rat := ((2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449 : Rat) / 2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201)
def q11EdgeS002G013082P06LogP6 : Rat := ((52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361 : Rat) / 692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641)
theorem q11EdgeS002G013082P06LogH6_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 6 0 = q11EdgeS002G013082P06LogH6 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P06LogH5_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 5 1 = q11EdgeS002G013082P06LogH5 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19344597494315900689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 297414873180276677959441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH6)) = q11EdgeS002G013082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 5 0 q11EdgeS002G013082P06LogH6 q11EdgeS002G013082P06LogH5 q11EdgeS002G013082P06LogH6_exact hBridge32
theorem q11EdgeS002G013082P06LogH4_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 4 2 = q11EdgeS002G013082P06LogH4 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH4 = N3.frac (3271737706360492300660052) (29444072444847391117984659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3271563604983043457553851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19344597494315900689 : Int) * (1 : Int) * (3271563604983043457553851 : Int) = (19344597494315900689 : Int) * 297414873180276677959441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH5) = N3.frac (19344597494315900689) (3271563604983043457553851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3271563604983043457553851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29444072444847391117984659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3271563604983043457553851 + (19344597494315900689 : Int) * 9) * (29444072444847391117984659 : Int) = (3271737706360492300660052 : Int) * 9 * 3271563604983043457553851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH5)) = N3.frac (3271737706360492300660052) (29444072444847391117984659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29444072444847391117984659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29444072444847391117984659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3271737706360492300660052 : Int) * 29444072444847391117984659 = (3271737706360492300660052 : Int) * 29444072444847391117984659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH5)) = q11EdgeS002G013082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 4 1 q11EdgeS002G013082P06LogH5 q11EdgeS002G013082P06LogH4 q11EdgeS002G013082P06LogH5_exact hBridge32
theorem q11EdgeS002G013082P06LogH3_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 3 3 = q11EdgeS002G013082P06LogH3 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH3 = N3.frac (1251078300748345934272978353561339844983361892345) (8757105072095165899690939125859722043128462215619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P06LogH4 = N3.frac (3271737706360492300660052) (29444072444847391117984659) := rfl
  have hInt19 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29444072444847391117984659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8757105072095165899690939125859722043128462215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19344597494315900689 : Int) * (3271737706360492300660052 : Int) * (8757105072095165899690939125859722043128462215619 : Int) = (63290449036520031415621295665267393581575828 : Int) * 297414873180276677959441 * 29444072444847391117984659 := rfl
  have hBridge23 : ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH4) = N3.frac (63290449036520031415621295665267393581575828) (8757105072095165899690939125859722043128462215619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8757105072095165899690939125859722043128462215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8757105072095165899690939125859722043128462215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8757105072095165899690939125859722043128462215619 + (63290449036520031415621295665267393581575828 : Int) * 7) * (8757105072095165899690939125859722043128462215619 : Int) = (1251078300748345934272978353561339844983361892345 : Int) * 7 * 8757105072095165899690939125859722043128462215619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH4)) = N3.frac (1251078300748345934272978353561339844983361892345) (8757105072095165899690939125859722043128462215619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8757105072095165899690939125859722043128462215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8757105072095165899690939125859722043128462215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1251078300748345934272978353561339844983361892345 : Int) * 8757105072095165899690939125859722043128462215619 = (1251078300748345934272978353561339844983361892345 : Int) * 8757105072095165899690939125859722043128462215619 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH4)) = q11EdgeS002G013082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 3 2 q11EdgeS002G013082P06LogH4 q11EdgeS002G013082P06LogH3 q11EdgeS002G013082P06LogH4_exact hBridge32
theorem q11EdgeS002G013082P06LogH2_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 2 4 = q11EdgeS002G013082P06LogH2 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH2 = N3.frac (2604614302474350668147508890491688476473584494495426658430059525325337504) (13022466472217707104547994915021780729285009482382254652600328673393544895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P06LogH3 = N3.frac (1251078300748345934272978353561339844983361892345) (8757105072095165899690939125859722043128462215619) := rfl
  have hInt19 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8757105072095165899690939125859722043128462215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2604493294443541420909598983004356145857001896476450930520065734678708979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19344597494315900689 : Int) * (1251078300748345934272978353561339844983361892345 : Int) * (2604493294443541420909598983004356145857001896476450930520065734678708979 : Int) = (24201606161849447581981497466466123316519603795145581998758129325705 : Int) * 297414873180276677959441 * 8757105072095165899690939125859722043128462215619 := rfl
  have hBridge23 : ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH3) = N3.frac (24201606161849447581981497466466123316519603795145581998758129325705) (2604493294443541420909598983004356145857001896476450930520065734678708979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2604493294443541420909598983004356145857001896476450930520065734678708979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13022466472217707104547994915021780729285009482382254652600328673393544895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2604493294443541420909598983004356145857001896476450930520065734678708979 + (24201606161849447581981497466466123316519603795145581998758129325705 : Int) * 5) * (13022466472217707104547994915021780729285009482382254652600328673393544895 : Int) = (2604614302474350668147508890491688476473584494495426658430059525325337504 : Int) * 5 * 2604493294443541420909598983004356145857001896476450930520065734678708979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH3)) = N3.frac (2604614302474350668147508890491688476473584494495426658430059525325337504) (13022466472217707104547994915021780729285009482382254652600328673393544895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13022466472217707104547994915021780729285009482382254652600328673393544895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13022466472217707104547994915021780729285009482382254652600328673393544895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2604614302474350668147508890491688476473584494495426658430059525325337504 : Int) * 13022466472217707104547994915021780729285009482382254652600328673393544895 = (2604614302474350668147508890491688476473584494495426658430059525325337504 : Int) * 13022466472217707104547994915021780729285009482382254652600328673393544895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH3)) = q11EdgeS002G013082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 2 3 q11EdgeS002G013082P06LogH3 q11EdgeS002G013082P06LogH2 q11EdgeS002G013082P06LogH3_exact hBridge32
theorem q11EdgeS002G013082P06LogH1_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 1 5 = q11EdgeS002G013082P06LogH1 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH1 = N3.frac (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821) (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P06LogH2 = N3.frac (2604614302474350668147508890491688476473584494495426658430059525325337504) (13022466472217707104547994915021780729285009482382254652600328673393544895) := rfl
  have hInt19 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13022466472217707104547994915021780729285009482382254652600328673393544895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19344597494315900689 : Int) * (2604614302474350668147508890491688476473584494495426658430059525325337504 : Int) * (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) = (50385215309304681387054427886243645741959530507904852963237745456626376876943902042671140256 : Int) * 297414873180276677959441 * 13022466472217707104547994915021780729285009482382254652600328673393544895 := rfl
  have hBridge23 : ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH2) = N3.frac (50385215309304681387054427886243645741959530507904852963237745456626376876943902042671140256) (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 + (50385215309304681387054427886243645741959530507904852963237745456626376876943902042671140256 : Int) * 3) * (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) = (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821 : Int) * 3 * 3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH2)) = N3.frac (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821) (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821 : Int) * 3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 = (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821 : Int) * 3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH2)) = q11EdgeS002G013082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 1 4 q11EdgeS002G013082P06LogH2 q11EdgeS002G013082P06LogH1 q11EdgeS002G013082P06LogH2_exact hBridge32
theorem q11EdgeS002G013082P06LogH0_exact : hsum (q11EdgeS002G013082P06LogY ^ 2) 0 6 = q11EdgeS002G013082P06LogH0 := by
  have hBridge1 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt2 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge6 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge8 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P06LogH0 = N3.frac (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164) (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P06LogH1 = N3.frac (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821) (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695) := rfl
  have hInt19 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19344597494315900689 : Int) * (1291075456658320765114703368425913557053010385453196046532992426905619653863190898785472678674821 : Int) * (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) = (24975335043845309113395406570688028078544657665721357086341652898191276499530297466116385940163269639882625560851669 : Int) * 297414873180276677959441 * 3873075214329034381299948941994081940221805277768064425040087567480489082458941864650290022603695 := rfl
  have hBridge23 : ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH1) = N3.frac (24975335043845309113395406570688028078544657665721357086341652898191276499530297466116385940163269639882625560851669) (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 + (24975335043845309113395406570688028078544657665721357086341652898191276499530297466116385940163269639882625560851669 : Int) * 1) * (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) = (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164 : Int) * 1 * 1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH1)) = N3.frac (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164) (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164 : Int) * 1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 = (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164 : Int) * 1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P06LogY ^ 2) * q11EdgeS002G013082P06LogH1)) = q11EdgeS002G013082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 0 5 q11EdgeS002G013082P06LogH1 q11EdgeS002G013082P06LogH0 q11EdgeS002G013082P06LogH1_exact hBridge32
theorem q11EdgeS002G013082P06LogP0_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P06LogP0 := by
  have hBridge1 : q11EdgeS002G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P06LogP1_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P06LogP1 := by
  have hBridge1 : q11EdgeS002G013082P06LogP1 = N3.frac (19344597494315900689) (297414873180276677959441) := rfl
  have hBridge2 : q11EdgeS002G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt4 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge8 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge10 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19344597494315900689 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 1 * 297414873180276677959441 := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogP0 * (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19344597494315900689 : Int) * 297414873180276677959441 = (19344597494315900689 : Int) * 297414873180276677959441 := rfl
  have hBridge19 : (q11EdgeS002G013082P06LogP0 * (q11EdgeS002G013082P06LogY ^ 2)) = q11EdgeS002G013082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 0 q11EdgeS002G013082P06LogP0 q11EdgeS002G013082P06LogP1 q11EdgeS002G013082P06LogP0_exact hBridge19
theorem q11EdgeS002G013082P06LogP2_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P06LogP2 := by
  have hBridge1 : q11EdgeS002G013082P06LogP2 = N3.frac (374213452217093023389664339977310674721) (88455606788840059592837768948078000435641032481) := rfl
  have hBridge2 : q11EdgeS002G013082P06LogP1 = N3.frac (19344597494315900689) (297414873180276677959441) := rfl
  have hBridge3 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt4 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge8 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge10 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge9.trans hBridge8
  have hInt11 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88455606788840059592837768948078000435641032481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19344597494315900689 : Int) * (19344597494315900689 : Int) * (88455606788840059592837768948078000435641032481 : Int) = (374213452217093023389664339977310674721 : Int) * 297414873180276677959441 * 297414873180276677959441 := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogP1 * (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (374213452217093023389664339977310674721) (88455606788840059592837768948078000435641032481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88455606788840059592837768948078000435641032481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88455606788840059592837768948078000435641032481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (374213452217093023389664339977310674721 : Int) * 88455606788840059592837768948078000435641032481 = (374213452217093023389664339977310674721 : Int) * 88455606788840059592837768948078000435641032481 := rfl
  have hBridge19 : (q11EdgeS002G013082P06LogP1 * (q11EdgeS002G013082P06LogY ^ 2)) = q11EdgeS002G013082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 1 q11EdgeS002G013082P06LogP1 q11EdgeS002G013082P06LogP2 q11EdgeS002G013082P06LogP1_exact hBridge19
theorem q11EdgeS002G013082P06LogP3_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P06LogP3 := by
  have hBridge1 : q11EdgeS002G013082P06LogP3 = N3.frac (7239008610098080731617032440292136175544868435685418782769) (26308013075187287079894939222266223695525271681580312429495613481603121) := rfl
  have hBridge2 : q11EdgeS002G013082P06LogP2 = N3.frac (374213452217093023389664339977310674721) (88455606788840059592837768948078000435641032481) := rfl
  have hBridge3 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt4 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge8 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge10 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge9.trans hBridge8
  have hInt11 : (88455606788840059592837768948078000435641032481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26308013075187287079894939222266223695525271681580312429495613481603121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (374213452217093023389664339977310674721 : Int) * (19344597494315900689 : Int) * (26308013075187287079894939222266223695525271681580312429495613481603121 : Int) = (7239008610098080731617032440292136175544868435685418782769 : Int) * 88455606788840059592837768948078000435641032481 * 297414873180276677959441 := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogP2 * (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (7239008610098080731617032440292136175544868435685418782769) (26308013075187287079894939222266223695525271681580312429495613481603121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26308013075187287079894939222266223695525271681580312429495613481603121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26308013075187287079894939222266223695525271681580312429495613481603121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7239008610098080731617032440292136175544868435685418782769 : Int) * 26308013075187287079894939222266223695525271681580312429495613481603121 = (7239008610098080731617032440292136175544868435685418782769 : Int) * 26308013075187287079894939222266223695525271681580312429495613481603121 := rfl
  have hBridge19 : (q11EdgeS002G013082P06LogP2 * (q11EdgeS002G013082P06LogY ^ 2)) = q11EdgeS002G013082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 2 q11EdgeS002G013082P06LogP2 q11EdgeS002G013082P06LogP3 q11EdgeS002G013082P06LogP2_exact hBridge19
theorem q11EdgeS002G013082P06LogP4_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P06LogP4 := by
  have hBridge1 : q11EdgeS002G013082P06LogP4 = N3.frac (140035707820234563422655448372887406721375643204656301246741103761616268427841) (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361) := rfl
  have hBridge2 : q11EdgeS002G013082P06LogP3 = N3.frac (7239008610098080731617032440292136175544868435685418782769) (26308013075187287079894939222266223695525271681580312429495613481603121) := rfl
  have hBridge3 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt4 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge8 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge10 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge9.trans hBridge8
  have hInt11 : (26308013075187287079894939222266223695525271681580312429495613481603121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7239008610098080731617032440292136175544868435685418782769 : Int) * (19344597494315900689 : Int) * (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 : Int) = (140035707820234563422655448372887406721375643204656301246741103761616268427841 : Int) * 26308013075187287079894939222266223695525271681580312429495613481603121 * 297414873180276677959441 := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogP3 * (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (140035707820234563422655448372887406721375643204656301246741103761616268427841) (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140035707820234563422655448372887406721375643204656301246741103761616268427841 : Int) * 7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 = (140035707820234563422655448372887406721375643204656301246741103761616268427841 : Int) * 7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 := rfl
  have hBridge19 : (q11EdgeS002G013082P06LogP3 * (q11EdgeS002G013082P06LogY ^ 2)) = q11EdgeS002G013082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 3 q11EdgeS002G013082P06LogP3 q11EdgeS002G013082P06LogP4 q11EdgeS002G013082P06LogP3_exact hBridge19
theorem q11EdgeS002G013082P06LogP5_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P06LogP5 := by
  have hBridge1 : q11EdgeS002G013082P06LogP5 = N3.frac (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449) (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201) := rfl
  have hBridge2 : q11EdgeS002G013082P06LogP4 = N3.frac (140035707820234563422655448372887406721375643204656301246741103761616268427841) (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361) := rfl
  have hBridge3 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt4 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge8 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge10 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge9.trans hBridge8
  have hInt11 : (7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140035707820234563422655448372887406721375643204656301246741103761616268427841 : Int) * (19344597494315900689 : Int) * (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 : Int) = (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449 : Int) * 7824394372381887638989795842412286747922838944985988737454722358546442590826145181111697015361 * 297414873180276677959441 := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogP4 * (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449) (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449 : Int) * 2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 = (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449 : Int) * 2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 := rfl
  have hBridge19 : (q11EdgeS002G013082P06LogP4 * (q11EdgeS002G013082P06LogY ^ 2)) = q11EdgeS002G013082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 4 q11EdgeS002G013082P06LogP4 q11EdgeS002G013082P06LogP5 q11EdgeS002G013082P06LogP4_exact hBridge19
theorem q11EdgeS002G013082P06LogP6_exact : (q11EdgeS002G013082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P06LogP6 := by
  have hBridge1 : q11EdgeS002G013082P06LogP6 = N3.frac (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361) (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641) := rfl
  have hBridge2 : q11EdgeS002G013082P06LogP5 = N3.frac (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449) (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201) := rfl
  have hBridge3 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hInt4 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge8 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge10 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge9.trans hBridge8
  have hInt11 : (2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2708934402614063114663099436146435159957081084472138210945186125065793113301759399380417918682449 : Int) * (19344597494315900689 : Int) * (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 : Int) = (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361 : Int) * 2327091259974429644147972018343884966391565590349014694251622974881415492761000428971462930393278326624086731511973201 * 297414873180276677959441 := rfl
  have hBridge15 : (q11EdgeS002G013082P06LogP5 * (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361) (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361 : Int) * 692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 = (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361 : Int) * 692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 := rfl
  have hBridge19 : (q11EdgeS002G013082P06LogP5 * (q11EdgeS002G013082P06LogY ^ 2)) = q11EdgeS002G013082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06LogY ^ 2) 5 q11EdgeS002G013082P06LogP5 q11EdgeS002G013082P06LogP6 q11EdgeS002G013082P06LogP5_exact hBridge19
def q11EdgeS002G013082P06LogPositive : QI := ⟨((744388117187 : Rat) / 1099511627776), ((744388117189 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P06LogPositive_exact : logPos q11EdgeS002G013082P06LogArgument q11EdgeS002G013082P06LogK = q11EdgeS002G013082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P06LogArgument q11EdgeS002G013082P06LogK q11EdgeS002G013082P06LogDown q11EdgeS002G013082P06LogUp q11EdgeS002G013082P06LogY q11EdgeS002G013082P06LogH0 q11EdgeS002G013082P06LogP6 q11EdgeS002G013082P06LogPositive
    q11EdgeS002G013082P06LogDown_exact q11EdgeS002G013082P06LogUp_exact q11EdgeS002G013082P06LogY_exact q11EdgeS002G013082P06LogH0_exact q11EdgeS002G013082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06LogDown = N3.frac (270479657577) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082P06LogUp = N3.frac (1081918630309) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P06LogY = N3.frac (-4398249367) (545357564521) := rfl
  have hBridge7 : q11EdgeS002G013082P06LogH0 = N3.frac (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164) (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495) := rfl
  have hBridge8 : q11EdgeS002G013082P06LogP6 = N3.frac (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361) (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (270479657577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270479657576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (545357564521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545357564520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4398249367 : Int) * 1 < (0 : Int) * 545357564521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4398249366 rfl
  have hBridge16 : q11EdgeS002G013082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082P06LogY) = N3.frac (4398249367) (545357564521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4398249367) (545357564521))
  have hInt18 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4398249367 : Int) * (1151935149022386519162359544486793746391903511880427995011639714219198860193194742638340266930612934948562814723987586164 : Int) * (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) = (-5066498040012762176735181236765448934927748155053169408749023530696652286091840274516807988958179374059528577419516680561670958188 : Int) * 545357564521 * 1151910173687342673853246149080223058363824967222762273654553372566300668916695212340874150544672771678922932098426734495 := rfl
  have hBridge22 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0) = N3.frac (-5066498040012762176735181236765448934927748155053169408749023530696652286091840274516807988958179374059528577419516680561670958188) (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5066498040012762176735181236765448934927748155053169408749023530696652286091840274516807988958179374059528577419516680561670958188 : Int) * (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) = (-10132996080025524353470362473530897869855496310106338817498047061393304572183680549033615977916358748119057154839033361123341916376 : Int) * 1 * 628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) = N3.frac (-10132996080025524353470362473530897869855496310106338817498047061393304572183680549033615977916358748119057154839033361123341916376) (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377448270356059420160838312554701428572699072150332918190487659107729907792771177693951010567244577948203955142448888736106596351118522102405902124597961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4398249367 : Int) * (52403245657074146621311213945762701727093410266158794273285506548452123682841197157868858481593698900802537611307361 : Int) * (377448270356059420160838312554701428572699072150332918190487659107729907792771177693951010567244577948203955142448888736106596351118522102405902124597961 : Int) = (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * 545357564521 * 692111551964225257518344337821715861572949794588025692461333997992140977875692814669964042387781591059347159252986942646128585157912156940641 := rfl
  have hBridge32 : ((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) = N3.frac (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487) (377448270356059420160838312554701428572699072150332918190487659107729907792771177693951010567244577948203955142448888736106596351118522102405902124597961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (545357564521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4398249367 : Int) * (-4398249367 : Int) * (297414873180276677959441 : Int) = (19344597494315900689 : Int) * 545357564521 * 545357564521 := rfl
  have hBridge37 : (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) = N3.frac (19344597494315900689) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082P06LogY ^ 2) = (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogY) := pow_two q11EdgeS002G013082P06LogY
  have hBridge39 : (q11EdgeS002G013082P06LogY ^ 2) = N3.frac (19344597494315900689) (297414873180276677959441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 297414873180276677959441 - (19344597494315900689 : Int) * 1) * (297414873180276677959441 : Int) = (297395528582782362058752 : Int) * 1 * 297414873180276677959441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2)) = N3.frac (297395528582782362058752) (297414873180276677959441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (377448270356059420160838312554701428572699072150332918190487659107729907792771177693951010567244577948203955142448888736106596351118522102405902124597961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297414873180276677959441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (377423720188857331800149355115615263306424101843759616622945858613976096116176557663867633155256373180505222313832765039285138519438465129173290363912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (297395528582782362058752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * 297414873180276677959441 * (377423720188857331800149355115615263306424101843759616622945858613976096116176557663867633155256373180505222313832765039285138519438465129173290363912192 : Int) = (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * 377448270356059420160838312554701428572699072150332918190487659107729907792771177693951010567244577948203955142448888736106596351118522102405902124597961 * (297395528582782362058752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))) = N3.frac (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487) (377423720188857331800149355115615263306424101843759616622945858613976096116176557663867633155256373180505222313832765039285138519438465129173290363912192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (377423720188857331800149355115615263306424101843759616622945858613976096116176557663867633155256373180505222313832765039285138519438465129173290363912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * (188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 : Int) = (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * 1 * 377423720188857331800149355115615263306424101843759616622945858613976096116176557663867633155256373180505222313832765039285138519438465129173290363912192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2)))) = N3.frac (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487) (188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G013082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G013082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G013082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1081918630309 : Int) * 274877906944 - (270479657577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G013082P06LogUp - q11EdgeS002G013082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081918630308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270479657577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1081918630308 : Int) = (1 : Int) * 1099511627776 * (270479657577 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082P06LogUp - q11EdgeS002G013082P06LogDown) / q11EdgeS002G013082P06LogDown) = N3.frac (1) (1081918630308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10132996080025524353470362473530897869855496310106338817498047061393304572183680549033615977916358748119057154839033361123341916376 : Int) * 188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 - (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * 628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895) * (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) = (-502251287557742076471087866173744060337914381703488585199230920433581852069191724999726422846623954340921420755996333890953341420909783739493329911084147 : Int) * 628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 * 188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) = N3.frac (-502251287557742076471087866173744060337914381703488585199230920433581852069191724999726422846623954340921420755996333890953341420909783739493329911084147) (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-502251287557742076471087866173744060337914381703488585199230920433581852069191724999726422846623954340921420755996333890953341420909783739493329911084147 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840) * (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 : Int) = (2010401647880917725062283794399491307568138873514029999875287289835161870788003837227522697266164674006333220931110878316563270488776156809583058581759680975793546925053 : Int) * 31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogK : Rat) * L2.lo)) = N3.frac (2010401647880917725062283794399491307568138873514029999875287289835161870788003837227522697266164674006333220931110878316563270488776156809583058581759680975793546925053) (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10132996080025524353470362473530897869855496310106338817498047061393304572183680549033615977916358748119057154839033361123341916376 : Int) * 188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 + (230482542039971864449247235446952375203398398453004218433961204187003907817862004161118905885682067341643356840926292560690487 : Int) * 628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895) * (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) = (-502251287557742076471087790114505187147199113451900887704947103312110362577799641792529041135334374446460047586757391615871118678602026233816784883223437 : Int) * 628202926869091298736958346432312531356721623254538286834407749344764468399022068438280070001207448373720114437654259779948298851895 * 188711860094428665900074677557807631653212050921879808311472929306988048058088278831933816577628186590252611156916382519642569259719232564586645181956096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) = N3.frac (-502251287557742076471087790114505187147199113451900887704947103312110362577799641792529041135334374446460047586757391615871118678602026233816784883223437) (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081918630308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-502251287557742076471087790114505187147199113451900887704947103312110362577799641792529041135334374446460047586757391615871118678602026233816784883223437 : Int) * 1081918630308 + (1 : Int) * 31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840) * (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) = (-502251287528962225525442704233828896966494893720401219633968169706418110300842534372831705003871049698259763093138871323955358927029054498993068908546957 : Int) * 31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 * 1081918630308 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogUp - q11EdgeS002G013082P06LogDown) / q11EdgeS002G013082P06LogDown)) = N3.frac (-502251287528962225525442704233828896966494893720401219633968169706418110300842534372831705003871049698259763093138871323955358927029054498993068908546957) (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-502251287528962225525442704233828896966494893720401219633968169706418110300842534372831705003871049698259763093138871323955358927029054498993068908546957 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840) * (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 : Int) = (2010401647883662385532939485437193476342260330592975696208985823763963780248047002812329878221320759082658707819821483304126371621624127043141835907427144600095151811587 : Int) * 31137456915580729873512321797038259222779988402110168371393033335653027929584566007269079735308650787391680840891203115741023927853673373156796455022755840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogUp - q11EdgeS002G013082P06LogDown) / q11EdgeS002G013082P06LogDown)) + ((q11EdgeS002G013082P06LogK : Rat) * L2.hi)) = N3.frac (2010401647883662385532939485437193476342260330592975696208985823763963780248047002812329878221320759082658707819821483304126371621624127043141835907427144600095151811587) (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744388117187 : Int) * 2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 ≤ (2010401647880917725062283794399491307568138873514029999875287289835161870788003837227522697266164674006333220931110878316563270488776156809583058581759680975793546925053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 863118664465205153005231720541890916656239246835527340782965810932711036466867484382008247765606073386567636597414355409515770379921193219404583533222832881663505072128 rfl
  have hInt115 : (2010401647880917725062283794399491307568138873514029999875287289835161870788003837227522697266164674006333220931110878316563270488776156809583058581759680975793546925053 : Int) * 1099511627776 < ((744388117187 : Int)+1) * 2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2106380629394346264680498431305782425359979739876944465876068282509540925201582490371283810731694149715208566643094974933828338950606434072922959250777167118336494927871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogK : Rat) * L2.lo))) = N3.frac (744388117187) 1099511627776 := root129_rdn_cert (744388117187 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744388117189 : Int)-1) * 2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 < (2010401647883662385532939485437193476342260330592975696208985823763963780248047002812329878221320759082658707819821483304126371621624127043141835907427144600095151811587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 911405472388734870221547744213979311840520973897725856645683677359493298173664016726169751690483140086734481026154587158353035287199724644030035986348932843857627840511 rfl
  have hInt119 : (2010401647883662385532939485437193476342260330592975696208985823763963780248047002812329878221320759082658707819821483304126371621624127043141835907427144600095151811587 : Int) * 1099511627776 ≤ (744388117189 : Int) * 2969499293859551417685730151847673342016218986712471806659034093442251961668449974753292058497300223101776203240509330343344109330527627292327542784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2058093821470816547464182407633694030175698012814745950013350416082758663494785958027122306806817083015041722214354743184991074043327902648297506797651067156142372159488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogUp - q11EdgeS002G013082P06LogDown) / q11EdgeS002G013082P06LogDown)) + ((q11EdgeS002G013082P06LogK : Rat) * L2.hi))) = N3.frac (744388117189) 1099511627776 := root129_rup_cert (744388117189 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082P06LogPositive.lo = N3.frac (744388117187) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082P06LogPositive.hi = N3.frac (744388117189) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744388117187 : Int) * 1099511627776 = (744388117187 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogK : Rat) * L2.lo))) = q11EdgeS002G013082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744388117189 : Int) * 1099511627776 = (744388117189 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082P06LogY * q11EdgeS002G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P06LogY) * q11EdgeS002G013082P06LogP6) / ((1 : Rat) - (q11EdgeS002G013082P06LogY ^ 2))))) + ((q11EdgeS002G013082P06LogUp - q11EdgeS002G013082P06LogDown) / q11EdgeS002G013082P06LogDown)) + ((q11EdgeS002G013082P06LogK : Rat) * L2.hi))) = q11EdgeS002G013082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082P06LogValue : QI := ⟨((744388117187 : Rat) / 1099511627776), ((744388117189 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P06LogValue_exact : logI q11EdgeS002G013082P06LogArgument = q11EdgeS002G013082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P06LogArgument q11EdgeS002G013082P06LogK q11EdgeS002G013082P06LogPositive q11EdgeS002G013082P06LogValue q11EdgeS002G013082P06LogK_exact q11EdgeS002G013082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06LogArgument = N3.frac (12136003074677610703632642360257428515601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (12136003074677610703632642360257428515601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12136003074677610703632642360257428515600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P06LogPositive.lo = N3.frac (744388117187) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P06LogPositive.hi = N3.frac (744388117189) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P06LogValue.lo = N3.frac (744388117187) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P06LogValue.hi = N3.frac (744388117189) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (744388117187 : Int) * 1099511627776 = (744388117187 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P06LogPositive.lo = q11EdgeS002G013082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (744388117189 : Int) * 1099511627776 = (744388117189 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P06LogPositive.hi = q11EdgeS002G013082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P06AtanMagnitude : Rat := ((109411278477147193449 : Rat) / 12852051068750000000)
def q11EdgeS002G013082P06AtanReduced : Rat := ((12852051068750000000 : Rat) / 109411278477147193449)
def q11EdgeS002G013082P06AtanRatio : Rat := ((12852051068750000000 : Rat) / 109411278477147193449)
def q11EdgeS002G013082P06AtanDown : Rat := ((64577344253 : Rat) / 549755813888)
def q11EdgeS002G013082P06AtanUp : Rat := ((129154688507 : Rat) / 1099511627776)
def q11EdgeS002G013082P06AtanIndex : Nat := 0
theorem q11EdgeS002G013082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P06AtanArgument = q11EdgeS002G013082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P06AtanArgument = N3.frac (109411278477147193449) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (109411278477147193449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109411278477147193449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P06AtanMagnitude = N3.frac (109411278477147193449) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109411278477147193449 : Int) * 12852051068750000000 = (109411278477147193449 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082P06AtanArgument = q11EdgeS002G013082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P06AtanMagnitude = q11EdgeS002G013082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P06AtanMagnitude = N3.frac (109411278477147193449) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (109411278477147193449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96559227408397193448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (109411278477147193449 : Int) = (12852051068750000000 : Int) * 1 * (109411278477147193449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P06AtanMagnitude) = N3.frac (12852051068750000000) (109411278477147193449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P06AtanReduced = N3.frac (12852051068750000000) (109411278477147193449) := rfl
  have hInt14 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 109411278477147193449 = (12852051068750000000 : Int) * 109411278477147193449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P06AtanMagnitude) = q11EdgeS002G013082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P06AtanIndex_exact : atIdx q11EdgeS002G013082P06AtanReduced = q11EdgeS002G013082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P06AtanReduced = N3.frac (12852051068750000000) (109411278477147193449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109411278477147193449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109411278477147193448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 109411278477147193449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6594869927147193448 rfl
  have hBridge13 : q11EdgeS002G013082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P06AtanIndex]
theorem q11EdgeS002G013082P06AtanRatio_exact : (q11EdgeS002G013082P06AtanReduced - (q11EdgeS002G013082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P06AtanReduced * ((q11EdgeS002G013082P06AtanIndex : Rat) / 4)) = q11EdgeS002G013082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P06AtanReduced = N3.frac (12852051068750000000) (109411278477147193449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 109411278477147193449) * (109411278477147193449 : Int) = (12852051068750000000 : Int) * 109411278477147193449 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P06AtanReduced - ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (109411278477147193449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109411278477147193449 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P06AtanReduced * ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P06AtanReduced * ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (109411278477147193449 : Int) = (12852051068750000000 : Int) * 109411278477147193449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P06AtanReduced - ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P06AtanReduced * ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (109411278477147193449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P06AtanRatio = N3.frac (12852051068750000000) (109411278477147193449) := rfl
  have hInt35 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109411278477147193449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 109411278477147193449 = (12852051068750000000 : Int) * 109411278477147193449 := rfl
  have hBridge38 : ((q11EdgeS002G013082P06AtanReduced - ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P06AtanReduced * ((q11EdgeS002G013082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P06AtanDown_exact : rdn q11EdgeS002G013082P06AtanRatio = q11EdgeS002G013082P06AtanDown := by
  have hBridge1 : q11EdgeS002G013082P06AtanRatio = N3.frac (12852051068750000000) (109411278477147193449) := rfl
  have hInt2 : 0 < (109411278477147193449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129154688506 : Int) * 109411278477147193449 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102425176182281202806 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((129154688506 : Int)+1) * 109411278477147193449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6986102294865990642 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P06AtanRatio) = N3.frac (129154688506) 1099511627776 := root129_rdn_cert (129154688506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129154688506 : Int) * 549755813888 = (64577344253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P06AtanRatio) = q11EdgeS002G013082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P06AtanUp_exact : rup q11EdgeS002G013082P06AtanRatio = q11EdgeS002G013082P06AtanUp := by
  have hBridge1 : q11EdgeS002G013082P06AtanRatio = N3.frac (12852051068750000000) (109411278477147193449) := rfl
  have hInt2 : 0 < (109411278477147193449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129154688507 : Int)-1) * 109411278477147193449 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102425176182281202805 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (129154688507 : Int) * 109411278477147193449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6986102294865990643 rfl
  have hBridge5 : (rup q11EdgeS002G013082P06AtanRatio) = N3.frac (129154688507) 1099511627776 := root129_rup_cert (129154688507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P06AtanUp = N3.frac (129154688507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129154688507 : Int) * 1099511627776 = (129154688507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P06AtanRatio) = q11EdgeS002G013082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P06AtanH0 : Rat := ((8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G013082P06AtanH1 : Rat := ((9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G013082P06AtanH2 : Rat := ((18945083646100106458228210067411448907862999923391799575762537139564048637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G013082P06AtanH3 : Rat := ((8947088075033083488771344105856509368228996257775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G013082P06AtanH4 : Rat := ((3287013903423295981289903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G013082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P06AtanP1 : Rat := ((4170233390770472128009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G013082P06AtanP2 : Rat := ((17390846533496989289168599341058716882304081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G013082P06AtanP3 : Rat := ((72523888907754060734704624549635470081828603482792469283095104729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G013082P06AtanP4 : Rat := ((302441543151644249002198738959382451738398698380184983332304350908688753300483349254561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G013082P06AtanP5 : Rat := ((1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G013082P06AtanP6 : Rat := ((5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G013082P06AtanH6_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 6 0 = q11EdgeS002G013082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P06AtanH5_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 5 1 = q11EdgeS002G013082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4170233390770472128009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH6)) = q11EdgeS002G013082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P06AtanDown ^ 2) 5 0 q11EdgeS002G013082P06AtanH6 q11EdgeS002G013082P06AtanH5 q11EdgeS002G013082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0fcddb2c38ecee0d : q11EdgeS002G013082P06AtanH4 = N3.frac (3287013903423295981289903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanH4_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 4 2 = q11EdgeS002G013082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH4 = N3.frac (3287013903423295981289903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0fcddb2c38ecee0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4170233390770472128009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4170233390770472128009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH5) = N3.frac (-4170233390770472128009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4170233390770472128009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3287013903423295981289903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH5)) = N3.frac (3287013903423295981289903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3287013903423295981289903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3287013903423295981289903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH5)) = q11EdgeS002G013082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P06AtanDown ^ 2) 4 1 q11EdgeS002G013082P06AtanH5 q11EdgeS002G013082P06AtanH4 q11EdgeS002G013082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d1523add1f6b794 : q11EdgeS002G013082P06AtanH3 = N3.frac (8947088075033083488771344105856509368228996257775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanH3_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 3 3 = q11EdgeS002G013082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH3 = N3.frac (8947088075033083488771344105856509368228996257775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d1523add1f6b794
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P06AtanH4 = N3.frac (3287013903423295981289903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0fcddb2c38ecee0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4170233390770472128009 : Int) * (3287013903423295981289903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13707615135982616801993685225070259413155193127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH4) = N3.frac (-13707615135982616801993685225070259413155193127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13707615135982616801993685225070259413155193127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8947088075033083488771344105856509368228996257775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH4)) = N3.frac (8947088075033083488771344105856509368228996257775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8947088075033083488771344105856509368228996257775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8947088075033083488771344105856509368228996257775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH4)) = q11EdgeS002G013082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P06AtanDown ^ 2) 3 2 q11EdgeS002G013082P06AtanH4 q11EdgeS002G013082P06AtanH3 q11EdgeS002G013082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ef1b471801867bb : q11EdgeS002G013082P06AtanH2 = N3.frac (18945083646100106458228210067411448907862999923391799575762537139564048637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanH2_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 2 4 = q11EdgeS002G013082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH2 = N3.frac (18945083646100106458228210067411448907862999923391799575762537139564048637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ef1b471801867bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P06AtanH3 = N3.frac (8947088075033083488771344105856509368228996257775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d1523add1f6b794
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4170233390770472128009 : Int) * (8947088075033083488771344105856509368228996257775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-37311445440667272108186636564093129266294829492902391029596001761519975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH3) = N3.frac (-37311445440667272108186636564093129266294829492902391029596001761519975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-37311445440667272108186636564093129266294829492902391029596001761519975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18945083646100106458228210067411448907862999923391799575762537139564048637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH3)) = N3.frac (18945083646100106458228210067411448907862999923391799575762537139564048637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18945083646100106458228210067411448907862999923391799575762537139564048637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18945083646100106458228210067411448907862999923391799575762537139564048637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH3)) = q11EdgeS002G013082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P06AtanDown ^ 2) 2 3 q11EdgeS002G013082P06AtanH3 q11EdgeS002G013082P06AtanH2 q11EdgeS002G013082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3eb24c0920159cd9 : q11EdgeS002G013082P06AtanH1 = N3.frac (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanH1_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 1 5 = q11EdgeS002G013082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH1 = N3.frac (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3eb24c0920159cd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P06AtanH2 = N3.frac (18945083646100106458228210067411448907862999923391799575762537139564048637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ef1b471801867bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4170233390770472128009 : Int) * (18945083646100106458228210067411448907862999923391799575762537139564048637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-79005420411906266146777175539765908182242892208307109166643050886722871078382197809900965973733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH2) = N3.frac (-79005420411906266146777175539765908182242892208307109166643050886722871078382197809900965973733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-79005420411906266146777175539765908182242892208307109166643050886722871078382197809900965973733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH2)) = N3.frac (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH2)) = q11EdgeS002G013082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P06AtanDown ^ 2) 1 4 q11EdgeS002G013082P06AtanH2 q11EdgeS002G013082P06AtanH1 q11EdgeS002G013082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da6f888c9e27d416 : q11EdgeS002G013082P06AtanH0 = N3.frac (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanH0_exact : hsum (-q11EdgeS002G013082P06AtanDown ^ 2) 0 6 = q11EdgeS002G013082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge8 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (-4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P06AtanH0 = N3.frac (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da6f888c9e27d416
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P06AtanH1 = N3.frac (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3eb24c0920159cd9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4170233390770472128009 : Int) * (9557967339309387269658887162842393046372927902017997380242861078154932532345992158739010012197147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-39858954546281613767730648522811691901382193412575035035697043864225403547703102464648039652014922452277822894728590323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH1) = N3.frac (-39858954546281613767730648522811691901382193412575035035697043864225403547703102464648039652014922452277822894728590323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-39858954546281613767730648522811691901382193412575035035697043864225403547703102464648039652014922452277822894728590323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH1)) = N3.frac (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P06AtanDown ^ 2)) * q11EdgeS002G013082P06AtanH1)) = q11EdgeS002G013082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P06AtanDown ^ 2) 0 5 q11EdgeS002G013082P06AtanH1 q11EdgeS002G013082P06AtanH0 q11EdgeS002G013082P06AtanH1_exact hBridge33
theorem q11EdgeS002G013082P06AtanP0_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08d168fbc6bfdd1c : q11EdgeS002G013082P06AtanP1 = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanP1_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP1 = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_08d168fbc6bfdd1c
  have hBridge2 : q11EdgeS002G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge10 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4170233390770472128009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06AtanP0 * (q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4170233390770472128009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4170233390770472128009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P06AtanP0 * (q11EdgeS002G013082P06AtanDown ^ 2)) = q11EdgeS002G013082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06AtanDown ^ 2) 0 q11EdgeS002G013082P06AtanP0 q11EdgeS002G013082P06AtanP1 q11EdgeS002G013082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e0ee5af9bf6addb : q11EdgeS002G013082P06AtanP2 = N3.frac (17390846533496989289168599341058716882304081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanP2_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP2 = N3.frac (17390846533496989289168599341058716882304081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e0ee5af9bf6addb
  have hBridge2 : q11EdgeS002G013082P06AtanP1 = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_08d168fbc6bfdd1c
  have hBridge3 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge10 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4170233390770472128009 : Int) * (4170233390770472128009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17390846533496989289168599341058716882304081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06AtanP1 * (q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (17390846533496989289168599341058716882304081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17390846533496989289168599341058716882304081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17390846533496989289168599341058716882304081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P06AtanP1 * (q11EdgeS002G013082P06AtanDown ^ 2)) = q11EdgeS002G013082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06AtanDown ^ 2) 1 q11EdgeS002G013082P06AtanP1 q11EdgeS002G013082P06AtanP2 q11EdgeS002G013082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06ce73b019b3aca5 : q11EdgeS002G013082P06AtanP3 = N3.frac (72523888907754060734704624549635470081828603482792469283095104729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanP3_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP3 = N3.frac (72523888907754060734704624549635470081828603482792469283095104729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06ce73b019b3aca5
  have hBridge2 : q11EdgeS002G013082P06AtanP2 = N3.frac (17390846533496989289168599341058716882304081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e0ee5af9bf6addb
  have hBridge3 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge10 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17390846533496989289168599341058716882304081 : Int) * (4170233390770472128009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (72523888907754060734704624549635470081828603482792469283095104729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06AtanP2 * (q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (72523888907754060734704624549635470081828603482792469283095104729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72523888907754060734704624549635470081828603482792469283095104729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (72523888907754060734704624549635470081828603482792469283095104729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P06AtanP2 * (q11EdgeS002G013082P06AtanDown ^ 2)) = q11EdgeS002G013082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06AtanDown ^ 2) 2 q11EdgeS002G013082P06AtanP2 q11EdgeS002G013082P06AtanP3 q11EdgeS002G013082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_653850bc0eac8e88 : q11EdgeS002G013082P06AtanP4 = N3.frac (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanP4_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP4 = N3.frac (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_653850bc0eac8e88
  have hBridge2 : q11EdgeS002G013082P06AtanP3 = N3.frac (72523888907754060734704624549635470081828603482792469283095104729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06ce73b019b3aca5
  have hBridge3 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge10 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72523888907754060734704624549635470081828603482792469283095104729 : Int) * (4170233390770472128009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06AtanP3 * (q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P06AtanP3 * (q11EdgeS002G013082P06AtanDown ^ 2)) = q11EdgeS002G013082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06AtanDown ^ 2) 3 q11EdgeS002G013082P06AtanP3 q11EdgeS002G013082P06AtanP4 q11EdgeS002G013082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d004ce2c8f95dcd1 : q11EdgeS002G013082P06AtanP5 = N3.frac (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanP5_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP5 = N3.frac (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d004ce2c8f95dcd1
  have hBridge2 : q11EdgeS002G013082P06AtanP4 = N3.frac (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_653850bc0eac8e88
  have hBridge3 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge10 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302441543151644249002198738959382451738398698380184983332304350908688753300483349254561 : Int) * (4170233390770472128009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06AtanP4 * (q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P06AtanP4 * (q11EdgeS002G013082P06AtanDown ^ 2)) = q11EdgeS002G013082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06AtanDown ^ 2) 4 q11EdgeS002G013082P06AtanP4 q11EdgeS002G013082P06AtanP5 q11EdgeS002G013082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b2676d09004e1a5 : q11EdgeS002G013082P06AtanP6 = N3.frac (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanP6_exact : (q11EdgeS002G013082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P06AtanP6 = N3.frac (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b2676d09004e1a5
  have hBridge2 : q11EdgeS002G013082P06AtanP5 = N3.frac (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d004ce2c8f95dcd1
  have hBridge3 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64577344253 : Int) * (64577344253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4170233390770472128009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P06AtanDown ^ 2) = (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanDown) := pow_two q11EdgeS002G013082P06AtanDown
  have hBridge10 : (q11EdgeS002G013082P06AtanDown ^ 2) = N3.frac (4170233390770472128009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1261251822007135459940816509740361291345505488924962118388025935228797409369415262803670520300223177519099049 : Int) * (4170233390770472128009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P06AtanP5 * (q11EdgeS002G013082P06AtanDown ^ 2)) = N3.frac (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P06AtanP5 * (q11EdgeS002G013082P06AtanDown ^ 2)) = q11EdgeS002G013082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P06AtanDown ^ 2) 5 q11EdgeS002G013082P06AtanP5 q11EdgeS002G013082P06AtanP6 q11EdgeS002G013082P06AtanP5_exact hBridge19
def q11EdgeS002G013082P06AtanSeries : QI := ⟨((2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Rat) / (45045 * 2 ^ 507)), ((2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G013082P06AtanShifted : QI := ⟨((2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Rat) / (45045 * 2 ^ 507)), ((2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G013082P06AtanPositive : QI := ⟨((523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471 : Rat) / (859165191650390625 * 2 ^ 507)), ((523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G013082P06AtanValue : QI := ⟨((799271649703 : Rat) / 549755813888), ((99908956213 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_2a26e396dc28a87f : q11EdgeS002G013082P06AtanSeries.lo = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee34ab84dc0c4580 : q11EdgeS002G013082P06AtanSeries.hi = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanSeries_exact : atser q11EdgeS002G013082P06AtanRatio = q11EdgeS002G013082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P06AtanRatio q11EdgeS002G013082P06AtanDown q11EdgeS002G013082P06AtanUp q11EdgeS002G013082P06AtanH0 q11EdgeS002G013082P06AtanP6 q11EdgeS002G013082P06AtanSeries
    q11EdgeS002G013082P06AtanDown_exact q11EdgeS002G013082P06AtanUp_exact q11EdgeS002G013082P06AtanH0_exact q11EdgeS002G013082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06AtanDown = N3.frac (64577344253) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082P06AtanUp = N3.frac (129154688507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P06AtanH0 = N3.frac (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da6f888c9e27d416
  have hBridge7 : q11EdgeS002G013082P06AtanP6 = N3.frac (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b2676d09004e1a5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (64577344253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64577344253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (64577344253 : Int) * (8697929939566158096347269284085036105513100787205842418048516501461305856499518322722579645031263970053000000235710925837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (561689215995839276856440750394852230711653940736876983803188990570817925854094412255137177953394474341828063670630585601969301164761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanH0) = N3.frac (561689215995839276856440750394852230711653940736876983803188990570817925854094412255137177953394474341828063670630585601969301164761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64577344253 : Int) * (5259714462304252488555266588185438757289201256562615079496684276351243177198248314014291510647011528693857401997810123523478163441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) = N3.frac (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) / (13 : Rat)) = N3.frac (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((561689215995839276856440750394852230711653940736876983803188990570817925854094412255137177953394474341828063670630585601969301164761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanH0) - ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) / (13 : Rat))) = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((561689215995839276856440750394852230711653940736876983803188990570817925854094412255137177953394474341828063670630585601969301164761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (339658391504704504579265393081439861231313262624444169438586342485986417398448761402677747244947478254123016895304794298904102688457656054573 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2206881936404699468640060644185454099925114404093251035274133552801538425296669915264255953229469898231779147088023910220120897368135530265166590587634953237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanH0) + ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) / (13 : Rat))) = N3.frac (2206881936404699468640060644185454099925114404093251035274133552801538425296669915264255953229469898231779147088023910220120897368135530265166590587634953237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((129154688507 : Int) * 549755813888 - (64577344253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G013082P06AtanUp - q11EdgeS002G013082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2206881936404699468640060644185454099925114404093251035274133552801538425296669915264255953229469898231779147088023910220120897368135530265166590587634953237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanH0) + ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P06AtanUp - q11EdgeS002G013082P06AtanDown)) = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P06AtanSeries.lo = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a26e396dc28a87f
  have hBridge52 : q11EdgeS002G013082P06AtanSeries.hi = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee34ab84dc0c4580
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanH0) - ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) / (13 : Rat))) = q11EdgeS002G013082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanH0) + ((q11EdgeS002G013082P06AtanDown * q11EdgeS002G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P06AtanUp - q11EdgeS002G013082P06AtanDown)) = q11EdgeS002G013082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e534bb14ec022f9e : q11EdgeS002G013082P06AtanShifted.lo = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1197e947841aa813 : q11EdgeS002G013082P06AtanShifted.hi = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanShifted_exact : atanS q11EdgeS002G013082P06AtanReduced = q11EdgeS002G013082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P06AtanReduced q11EdgeS002G013082P06AtanRatio q11EdgeS002G013082P06AtanIndex q11EdgeS002G013082P06AtanSeries q11EdgeS002G013082P06AtanShifted
    q11EdgeS002G013082P06AtanIndex_exact q11EdgeS002G013082P06AtanRatio_exact q11EdgeS002G013082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06AtanSeries.lo = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a26e396dc28a87f
  have hBridge5 : q11EdgeS002G013082P06AtanSeries.hi = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee34ab84dc0c4580
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P06AtanSeries.lo) = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P06AtanSeries.hi) = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P06AtanShifted.lo = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e534bb14ec022f9e
  have hBridge17 : q11EdgeS002G013082P06AtanShifted.hi = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1197e947841aa813
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P06AtanSeries.lo) = q11EdgeS002G013082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P06AtanSeries.hi) = q11EdgeS002G013082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28501c66870fc49b : q11EdgeS002G013082P06AtanPositive.lo = N3.frac (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a69a17308620164a : q11EdgeS002G013082P06AtanPositive.hi = N3.frac (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P06AtanPositive_exact : atanP q11EdgeS002G013082P06AtanMagnitude = q11EdgeS002G013082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P06AtanMagnitude q11EdgeS002G013082P06AtanReduced q11EdgeS002G013082P06AtanShifted q11EdgeS002G013082P06AtanPositive
    q11EdgeS002G013082P06AtanReduced_exact q11EdgeS002G013082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06AtanMagnitude = N3.frac (109411278477147193449) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (109411278477147193449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96559227408397193448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P06AtanShifted.lo = N3.frac (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e534bb14ec022f9e
  have hBridge24 : q11EdgeS002G013082P06AtanShifted.hi = N3.frac (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1197e947841aa813
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2206881936421864893865766683011453129126290328927533945837652061772540711093340431618642713771256908536038790135008090409618426827159633544521270862491134997 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P06AtanShifted.hi) = N3.frac (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2206881936402345635986933041968719790751060025854918034364146154707329021943242029391684703312949341443371661063722837713036435143644124833535579031176762347 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P06AtanShifted.lo) = N3.frac (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P06AtanPositive.lo = N3.frac (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28501c66870fc49b
  have hBridge46 : q11EdgeS002G013082P06AtanPositive.hi = N3.frac (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a69a17308620164a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P06AtanShifted.hi) = q11EdgeS002G013082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P06AtanShifted.lo) = q11EdgeS002G013082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P06AtanValue_exact : atanI q11EdgeS002G013082P06AtanArgument = q11EdgeS002G013082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P06AtanArgument q11EdgeS002G013082P06AtanMagnitude q11EdgeS002G013082P06AtanPositive q11EdgeS002G013082P06AtanValue
    q11EdgeS002G013082P06AtanMagnitude_exact q11EdgeS002G013082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06AtanArgument = N3.frac (109411278477147193449) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (109411278477147193449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109411278477147193449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P06AtanPositive.lo = N3.frac (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28501c66870fc49b
  have hBridge10 : q11EdgeS002G013082P06AtanPositive.hi = N3.frac (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a69a17308620164a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1598543299406 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9597107115787021305584835002651926229553908874852962212528178121570526389617289086771793997103243184639987603789722967863606635267610472610979049073745742201263275114496 rfl
  have hInt13 : (523370275039817260293953574383854997553699181993586197819875894858711419034253648447425325380031564738596106474728467377385615710473965617686682839777679319508756585257471 : Int) * 1099511627776 < ((1598543299406 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 350387951313611686054630325870393004951106835666186719043025678509021140746731747350525328338883946168049686923861506032649555769784654005140933854401454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P06AtanPositive.lo) = N3.frac (1598543299406) 1099511627776 := root129_rdn_cert (1598543299406 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1598543299408 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58960557656544381589605948045219018107895891938842844900915794599561585245644581391424449050635078179999826452856463216456839074631825625567370273965887210190240871350271 rfl
  have hInt17 : (523370275040189560594040579316251879288880352384755162242348448822986359436344757006452574381498290067050809727691157319979256490405837270024638586940009822386102575556097 : Int) * 1099511627776 ≤ (1598543299408 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301024500772854325770609212827825913072764852602196836354638062031030081890704455045872673285352111172689848074794765784056323330420438852184542629509312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G013082P06AtanPositive.hi) = N3.frac (1598543299408) 1099511627776 := root129_rup_cert (1598543299408 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P06AtanValue.lo = N3.frac (799271649703) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G013082P06AtanValue.hi = N3.frac (99908956213) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598543299406 : Int) * 549755813888 = (799271649703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P06AtanPositive.lo) = q11EdgeS002G013082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598543299408 : Int) * 68719476736 = (99908956213 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P06AtanPositive.hi) = q11EdgeS002G013082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P06 : EV := ⟨⟨((-751732632981 : Rat) / 1099511627776), ((-751732632979 : Rat) / 1099511627776)⟩, ⟨((744388117187 : Rat) / 2199023255552), ((744388117189 : Rat) / 2199023255552)⟩, ⟨((799271649703 : Rat) / 549755813888), ((99908956213 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G013082P06AtU_exact : edge q11EdgeS002G013082P06U q11EdgeS002G013082Y = q11EdgeS002G013082P06 := by
  refine q11Edge082_exact q11EdgeS002G013082P06U q11EdgeS002G013082Y q11EdgeS002G013082P06LogArgument q11EdgeS002G013082P06AtanArgument q11EdgeS002G013082P06LogValue q11EdgeS002G013082P06AtanValue q11EdgeS002G013082P06
    q11EdgeS002G013082P06LogArgument_exact q11EdgeS002G013082P06AtanArgument_exact q11EdgeS002G013082P06LogValue_exact q11EdgeS002G013082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P06U = N3.frac (109411278477147193449) (78528165991004005000) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (78528165991004005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78528165991004004999 rfl
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (109411278477147193449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109411278477147193449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P06LogValue.lo = N3.frac (744388117187) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P06LogValue.hi = N3.frac (744388117189) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (744388117187 : Int) * (2199023255552 : Int) = (744388117187 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) = N3.frac (744388117187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (744388117189 : Int) * (2199023255552 : Int) = (744388117189 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) = N3.frac (744388117189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P06AtanValue.lo = N3.frac (799271649703) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G013082P06AtanValue.hi = N3.frac (99908956213) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((744388117187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454635138365 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1454635138365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2031591332118417357884358656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109411278477147193449 : Int) * (-1454635138365 : Int) * (2031591332118417357884358656000 : Int) = (-1872394002427018285095971018481 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1872394002427018285095971018481) (2031591332118417357884358656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (799271649703 : Int) * (539641447593954610688032768 : Int) = (128403500747337709626015625 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.lo) = N3.frac (128403500747337709626015625) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2031591332118417357884358656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1872394002427018285095971018481 : Int) * 539641447593954610688032768 + (128403500747337709626015625 : Int) * 2031591332118417357884358656000) * (34537052646013095084034097152000 : Int) = (-23612873993429697430566507314177 : Int) * 2031591332118417357884358656000 * 539641447593954610688032768 := rfl
  have hBridge57 : ((q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.lo)) = N3.frac (-23612873993429697430566507314177) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((744388117189 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454635138363 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1454635138363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109411278477147193449 : Int) * (-1454635138363 : Int) * (172685263230065475420170485760000 : Int) = (-159153490206077731676203242183987 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159153490206077731676203242183987) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67455180949244326336004096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (99908956213 : Int) * (67455180949244326336004096 : Int) = (16050437593437295033046875 : Int) * 15705633198200801 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.hi) = N3.frac (16050437593437295033046875) (67455180949244326336004096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67455180949244326336004096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159153490206077731676203242183987 : Int) * 67455180949244326336004096 + (16050437593437295033046875 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-118064369966878256391603242183987 : Int) * 172685263230065475420170485760000 * 67455180949244326336004096 := rfl
  have hBridge77 : ((q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.hi)) = N3.frac (-118064369966878256391603242183987) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34537052646013095084034097152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-751732632981 : Int) * 34537052646013095084034097152000 ≤ (-23612873993429697430566507314177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5372768824714112416350258331648 rfl
  have hInt80 : (-23612873993429697430566507314177 : Int) * 1099511627776 < ((-751732632981 : Int)+1) * 34537052646013095084034097152000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29164283821298982667683838820351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.lo))) = N3.frac (-751732632981) 1099511627776 := root129_rdn_cert (-751732632981 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-751732632979 : Int)-1) * 172685263230065475420170485760000 < (-118064369966878256391603242183987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151300445047874148775700713177087 rfl
  have hInt84 : (-118064369966878256391603242183987 : Int) * 1099511627776 ≤ (-751732632979 : Int) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21384818182191326644469772582912 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.hi))) = N3.frac (-751732632979) 1099511627776 := root129_rup_cert (-751732632979 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P06.g.lo = N3.frac (-751732632981) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-751732632981 : Int) * 1099511627776 = (-751732632981 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.lo))) = q11EdgeS002G013082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P06.g.hi = N3.frac (-751732632979) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-751732632979 : Int) * 1099511627776 = (-751732632979 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P06AtanValue.hi))) = q11EdgeS002G013082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P06.l.lo = N3.frac (744388117187) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744388117187 : Int) * 2199023255552 = (744388117187 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.lo) = q11EdgeS002G013082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P06.l.hi = N3.frac (744388117189) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (744388117189 : Int) * 2199023255552 = (744388117189 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P06LogValue.hi) = q11EdgeS002G013082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P06.a.lo = N3.frac (799271649703) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (799271649703 : Int) * 549755813888 = (799271649703 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G013082P06AtanValue.lo = q11EdgeS002G013082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P06.a.hi = N3.frac (99908956213) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (99908956213 : Int) * 68719476736 = (99908956213 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G013082P06AtanValue.hi = q11EdgeS002G013082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P06_exact : edge (q11EdgeS002G013082X - pinnedEdge 6) q11EdgeS002G013082Y = q11EdgeS002G013082P06 := by
  rw [q11EdgeS002G013082P06U_exact]
  exact q11EdgeS002G013082P06AtU_exact

end Li2Lean.P0.Q11Data
end
