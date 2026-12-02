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
def q11EdgeS002G013082P08U : Rat := ((89779236979396192199 : Rat) / 78528165991004005000)
def q11EdgeS002G013082P08LogArgument : Rat := ((8225486609276338730314223721900548455601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082P08AtanArgument : Rat := ((89779236979396192199 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082P08U_exact : q11EdgeS002G013082X - pinnedEdge 8 = q11EdgeS002G013082P08U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (40 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (89779236979396192199 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 8) = N3.frac (89779236979396192199) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P08U = N3.frac (89779236979396192199) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89779236979396192199 : Int) * 78528165991004005000 = (89779236979396192199 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 8) = q11EdgeS002G013082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P08LogArgument_exact : q11EdgeS002G013082P08U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P08LogArgument := by
  have hBridge1 : q11EdgeS002G013082P08U = N3.frac (89779236979396192199) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89779236979396192199 : Int) * (89779236979396192199 : Int) * (6166672853910678022690587926040025000000 : Int) = (8060311392602580713087661221900548455601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082P08U * q11EdgeS002G013082P08U) = N3.frac (8060311392602580713087661221900548455601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08U ^ 2) = (q11EdgeS002G013082P08U * q11EdgeS002G013082P08U) := pow_two q11EdgeS002G013082P08U
  have hBridge8 : (q11EdgeS002G013082P08U ^ 2) = N3.frac (8060311392602580713087661221900548455601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8060311392602580713087661221900548455601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (8225486609276338730314223721900548455601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P08U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P08LogArgument = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8225486609276338730314223721900548455601 : Int) * 6166672853910678022690587926040025000000 = (8225486609276338730314223721900548455601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P08U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P08AtanArgument_exact : q11EdgeS002G013082P08U / q11EdgeS002G013082Y = q11EdgeS002G013082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P08U = N3.frac (89779236979396192199) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89779236979396192199 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (89779236979396192199 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P08U / q11EdgeS002G013082Y) = N3.frac (89779236979396192199) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P08AtanArgument = N3.frac (89779236979396192199) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89779236979396192199 : Int) * 12852051068750000000 = (89779236979396192199 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P08U / q11EdgeS002G013082Y) = q11EdgeS002G013082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P08LogK : Int := 1
def q11EdgeS002G013082P08LogDown : Rat := ((733298034877 : Rat) / 1099511627776)
def q11EdgeS002G013082P08LogUp : Rat := ((366649017439 : Rat) / 549755813888)
def q11EdgeS002G013082P08LogY : Rat := ((-366213592899 : Rat) / 1832809662653)
theorem q11EdgeS002G013082P08LogK_exact : logRed q11EdgeS002G013082P08LogArgument = q11EdgeS002G013082P08LogK := by
  have hBridge1 : q11EdgeS002G013082P08LogArgument = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2594369418614356390402429472100706904401 : Int) * 8225486609276338730314223721900548455601 + (-3460529108301150343138494162065393868724 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P08LogArgument.num = (8225486609276338730314223721900548455601 : Int) ∧ q11EdgeS002G013082P08LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (2594369418614356390402429472100706904401) (-3460529108301150343138494162065393868724) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8225486609276338730314223721900548455601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8225486609276338730314223721900548455601 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8225486609276338730314223721900548455601 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8225486609276338730314223721900548455601 : Int) * 1 * (6166672853910678022690587926040025000000 : Int) = (8225486609276338730314223721900548455601 : Int) * 6166672853910678022690587926040025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P08LogArgument / pow2z (0 : Int)) = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt41 : (4 : Int) * 6166672853910678022690587926040025000000 < (8225486609276338730314223721900548455601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9768412186304100180319461541545366802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8225486609276338730314223721900548455601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G013082P08LogDown_exact : rdn (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK) = q11EdgeS002G013082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogArgument = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12333345707821356045381175852080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8225486609276338730314223721900548455601 : Int) * 1 * (12333345707821356045381175852080050000000 : Int) = (8225486609276338730314223721900548455601 : Int) * 6166672853910678022690587926040025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK) = N3.frac (8225486609276338730314223721900548455601) (12333345707821356045381175852080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12333345707821356045381175852080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733298034877 : Int) * 12333345707821356045381175852080050000000 ≤ (8225486609276338730314223721900548455601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11035101717984915694838474909114524373376 rfl
  have hInt18 : (8225486609276338730314223721900548455601 : Int) * 1099511627776 < ((733298034877 : Int)+1) * 12333345707821356045381175852080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1298243989836440350542700942965525626623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK)) = N3.frac (733298034877) 1099511627776 := root129_rdn_cert (733298034877 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P08LogDown = N3.frac (733298034877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733298034877 : Int) * 1099511627776 = (733298034877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK)) = q11EdgeS002G013082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P08LogUp_exact : rup (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK) = q11EdgeS002G013082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogArgument = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12333345707821356045381175852080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8225486609276338730314223721900548455601 : Int) * 1 * (12333345707821356045381175852080050000000 : Int) = (8225486609276338730314223721900548455601 : Int) * 6166672853910678022690587926040025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK) = N3.frac (8225486609276338730314223721900548455601) (12333345707821356045381175852080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12333345707821356045381175852080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733298034878 : Int)-1) * 12333345707821356045381175852080050000000 < (8225486609276338730314223721900548455601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11035101717984915694838474909114524373375 rfl
  have hInt18 : (8225486609276338730314223721900548455601 : Int) * 1099511627776 ≤ (733298034878 : Int) * 12333345707821356045381175852080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1298243989836440350542700942965525626624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK)) = N3.frac (733298034878) 1099511627776 := root129_rup_cert (733298034878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P08LogUp = N3.frac (366649017439) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733298034878 : Int) * 549755813888 = (366649017439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P08LogArgument / pow2z q11EdgeS002G013082P08LogK)) = q11EdgeS002G013082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P08LogY_exact : logCoordinate q11EdgeS002G013082P08LogDown = q11EdgeS002G013082P08LogY := by
  have hBridge1 : q11EdgeS002G013082P08LogDown = N3.frac (733298034877) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733298034877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366213592899 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P08LogDown - (1 : Rat)) = N3.frac (-366213592899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733298034877 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832809662653 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P08LogDown + (1 : Rat)) = N3.frac (1832809662653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366213592899 : Int) * 1099511627776 * (1832809662653 : Int) = (-366213592899 : Int) * 1099511627776 * (1832809662653 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P08LogDown - (1 : Rat)) / (q11EdgeS002G013082P08LogDown + (1 : Rat))) = N3.frac (-366213592899) (1832809662653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P08LogDown = ((q11EdgeS002G013082P08LogDown - (1 : Rat)) / (q11EdgeS002G013082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P08LogDown = N3.frac (-366213592899) (1832809662653) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt23 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366213592899 : Int) * 1832809662653 = (-366213592899 : Int) * 1832809662653 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P08LogDown = q11EdgeS002G013082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P08LogH0 : Rat := ((2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084 : Rat) / 2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245)
def q11EdgeS002G013082P08LogH1 : Rat := ((652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117 : Rat) / 1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415)
def q11EdgeS002G013082P08LogH2 : Rat := ((39021295800274738557417467047852627213759963407182728052335978942935534304 : Rat) / 189528357613211614002556122958817446979473740261903452782310249214408659645)
def q11EdgeS002G013082P08LogH3 : Rat := ((11646007674520593612999225739583392956535563858325 : Rat) / 78989161425976353870111359261183903610610355718967)
def q11EdgeS002G013082P08LogH4 : Rat := ((3468919583206562802000028 : Rat) / 30232721335627832966985681)
def q11EdgeS002G013082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P08LogP1 : Rat := ((134112395623994503224201 : Rat) / 3359191259514203662998409)
def q11EdgeS002G013082P08LogP2 : Rat := ((17986134660006819977834776196807392184472088401 : Rat) / 11284165917996621981444479894454843372944336531281)
def q11EdgeS002G013082P08LogP3 : Rat := ((2412163607269274505655807735630501954457427117085989649304886394592601 : Rat) / 37905671522642322800511224591763489395894748052380690556462049842881731929)
def q11EdgeS002G013082P08LogP4 : Rat := ((323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801 : Rat) / 127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961)
def q11EdgeS002G013082P08LogP5 : Rat := ((43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001 : Rat) / 427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049)
def q11EdgeS002G013082P08LogP6 : Rat := ((5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201 : Rat) / 1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041)
theorem q11EdgeS002G013082P08LogH6_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 6 0 = q11EdgeS002G013082P08LogH6 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P08LogH5_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 5 1 = q11EdgeS002G013082P08LogH5 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134112395623994503224201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3359191259514203662998409 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH6)) = q11EdgeS002G013082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 5 0 q11EdgeS002G013082P08LogH6 q11EdgeS002G013082P08LogH5 q11EdgeS002G013082P08LogH6_exact hBridge32
theorem q11EdgeS002G013082P08LogH4_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 4 2 = q11EdgeS002G013082P08LogH4 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH4 = N3.frac (3468919583206562802000028) (30232721335627832966985681) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134112395623994503224201 : Int) * (1 : Int) * (3359191259514203662998409 : Int) = (12192035965817682111291 : Int) * 3359191259514203662998409 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH5) = N3.frac (12192035965817682111291) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30232721335627832966985681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3359191259514203662998409 + (12192035965817682111291 : Int) * 9) * (30232721335627832966985681 : Int) = (3468919583206562802000028 : Int) * 9 * 3359191259514203662998409 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH5)) = N3.frac (3468919583206562802000028) (30232721335627832966985681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30232721335627832966985681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30232721335627832966985681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3468919583206562802000028 : Int) * 30232721335627832966985681 = (3468919583206562802000028 : Int) * 30232721335627832966985681 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH5)) = q11EdgeS002G013082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 4 1 q11EdgeS002G013082P08LogH5 q11EdgeS002G013082P08LogH4 q11EdgeS002G013082P08LogH5_exact hBridge32
theorem q11EdgeS002G013082P08LogH3_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 3 3 = q11EdgeS002G013082P08LogH3 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH3 = N3.frac (11646007674520593612999225739583392956535563858325) (78989161425976353870111359261183903610610355718967) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P08LogH4 = N3.frac (3468919583206562802000028) (30232721335627832966985681) := rfl
  have hInt19 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30232721335627832966985681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11284165917996621981444479894454843372944336531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134112395623994503224201 : Int) * (3468919583206562802000028 : Int) * (11284165917996621981444479894454843372944336531281 : Int) = (51691679503424518793535120732649940513032475292 : Int) * 3359191259514203662998409 * 30232721335627832966985681 := rfl
  have hBridge23 : ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH4) = N3.frac (51691679503424518793535120732649940513032475292) (11284165917996621981444479894454843372944336531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11284165917996621981444479894454843372944336531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78989161425976353870111359261183903610610355718967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11284165917996621981444479894454843372944336531281 + (51691679503424518793535120732649940513032475292 : Int) * 7) * (78989161425976353870111359261183903610610355718967 : Int) = (11646007674520593612999225739583392956535563858325 : Int) * 7 * 11284165917996621981444479894454843372944336531281 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH4)) = N3.frac (11646007674520593612999225739583392956535563858325) (78989161425976353870111359261183903610610355718967) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78989161425976353870111359261183903610610355718967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78989161425976353870111359261183903610610355718967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11646007674520593612999225739583392956535563858325 : Int) * 78989161425976353870111359261183903610610355718967 = (11646007674520593612999225739583392956535563858325 : Int) * 78989161425976353870111359261183903610610355718967 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH4)) = q11EdgeS002G013082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 3 2 q11EdgeS002G013082P08LogH4 q11EdgeS002G013082P08LogH3 q11EdgeS002G013082P08LogH4_exact hBridge32
theorem q11EdgeS002G013082P08LogH2_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 2 4 = q11EdgeS002G013082P08LogH2 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH2 = N3.frac (39021295800274738557417467047852627213759963407182728052335978942935534304) (189528357613211614002556122958817446979473740261903452782310249214408659645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P08LogH3 = N3.frac (11646007674520593612999225739583392956535563858325) (78989161425976353870111359261183903610610355718967) := rfl
  have hInt19 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78989161425976353870111359261183903610610355718967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134112395623994503224201 : Int) * (11646007674520593612999225739583392956535563858325 : Int) * (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) = (223124855526483151381248491217827563573043070960407499174785820010760475 : Int) * 3359191259514203662998409 * 78989161425976353870111359261183903610610355718967 := rfl
  have hBridge23 : ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH3) = N3.frac (223124855526483151381248491217827563573043070960407499174785820010760475) (37905671522642322800511224591763489395894748052380690556462049842881731929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189528357613211614002556122958817446979473740261903452782310249214408659645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37905671522642322800511224591763489395894748052380690556462049842881731929 + (223124855526483151381248491217827563573043070960407499174785820010760475 : Int) * 5) * (189528357613211614002556122958817446979473740261903452782310249214408659645 : Int) = (39021295800274738557417467047852627213759963407182728052335978942935534304 : Int) * 5 * 37905671522642322800511224591763489395894748052380690556462049842881731929 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH3)) = N3.frac (39021295800274738557417467047852627213759963407182728052335978942935534304) (189528357613211614002556122958817446979473740261903452782310249214408659645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189528357613211614002556122958817446979473740261903452782310249214408659645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189528357613211614002556122958817446979473740261903452782310249214408659645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39021295800274738557417467047852627213759963407182728052335978942935534304 : Int) * 189528357613211614002556122958817446979473740261903452782310249214408659645 = (39021295800274738557417467047852627213759963407182728052335978942935534304 : Int) * 189528357613211614002556122958817446979473740261903452782310249214408659645 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH3)) = q11EdgeS002G013082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 2 3 q11EdgeS002G013082P08LogH3 q11EdgeS002G013082P08LogH2 q11EdgeS002G013082P08LogH3_exact hBridge32
theorem q11EdgeS002G013082P08LogH1_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 1 5 = q11EdgeS002G013082P08LogH1 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH1 = N3.frac (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117) (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P08LogH2 = N3.frac (39021295800274738557417467047852627213759963407182728052335978942935534304) (189528357613211614002556122958817446979473740261903452782310249214408659645) := rfl
  have hInt19 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189528357613211614002556122958817446979473740261903452782310249214408659645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636662002324382732401454341397482614980768403301348653785092811039407969688505192616879155457504805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134112395623994503224201 : Int) * (39021295800274738557417467047852627213759963407182728052335978942935534304 : Int) * (636662002324382732401454341397482614980768403301348653785092811039407969688505192616879155457504805 : Int) = (5233239460127360933991137809929141416034756512739665863247834057761974817691400984049020638491104 : Int) * 3359191259514203662998409 * 189528357613211614002556122958817446979473740261903452782310249214408659645 := rfl
  have hBridge23 : ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH2) = N3.frac (5233239460127360933991137809929141416034756512739665863247834057761974817691400984049020638491104) (636662002324382732401454341397482614980768403301348653785092811039407969688505192616879155457504805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636662002324382732401454341397482614980768403301348653785092811039407969688505192616879155457504805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636662002324382732401454341397482614980768403301348653785092811039407969688505192616879155457504805 + (5233239460127360933991137809929141416034756512739665863247834057761974817691400984049020638491104 : Int) * 3) * (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 : Int) = (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117 : Int) * 3 * 636662002324382732401454341397482614980768403301348653785092811039407969688505192616879155457504805 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH2)) = N3.frac (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117) (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117 : Int) * 1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 = (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117 : Int) * 1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH2)) = q11EdgeS002G013082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 1 4 q11EdgeS002G013082P08LogH2 q11EdgeS002G013082P08LogH1 q11EdgeS002G013082P08LogH2_exact hBridge32
theorem q11EdgeS002G013082P08LogH0_exact : hsum (q11EdgeS002G013082P08LogY ^ 2) 0 6 = q11EdgeS002G013082P08LogH0 := by
  have hBridge1 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt2 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge6 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge8 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P08LogH0 = N3.frac (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084) (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P08LogH1 = N3.frac (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117) (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415) := rfl
  have hInt19 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134112395623994503224201 : Int) * (652361720704764815203427754827270039228872672839567651374836313212693894141579395569026217372978117 : Int) * (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) = (29163264392369075037439596382612239458666664113335181764788146058582227173533539282341041387750620774350969236176639269839 : Int) * 3359191259514203662998409 * 1909986006973148197204363024192447844942305209904045961355278433118223909065515577850637466372514415 := rfl
  have hBridge23 : ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH1) = N3.frac (29163264392369075037439596382612239458666664113335181764788146058582227173533539282341041387750620774350969236176639269839) (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 + (29163264392369075037439596382612239458666664113335181764788146058582227173533539282341041387750620774350969236176639269839 : Int) * 1) * (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) = (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084 : Int) * 1 * 2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH1)) = N3.frac (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084) (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084 : Int) * 2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 = (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084 : Int) * 2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P08LogY ^ 2) * q11EdgeS002G013082P08LogH1)) = q11EdgeS002G013082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 0 5 q11EdgeS002G013082P08LogH1 q11EdgeS002G013082P08LogH0 q11EdgeS002G013082P08LogH1_exact hBridge32
theorem q11EdgeS002G013082P08LogP0_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P08LogP0 := by
  have hBridge1 : q11EdgeS002G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P08LogP1_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P08LogP1 := by
  have hBridge1 : q11EdgeS002G013082P08LogP1 = N3.frac (134112395623994503224201) (3359191259514203662998409) := rfl
  have hBridge2 : q11EdgeS002G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt4 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge8 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge10 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134112395623994503224201 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1 * 3359191259514203662998409 := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogP0 * (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134112395623994503224201 : Int) * 3359191259514203662998409 = (134112395623994503224201 : Int) * 3359191259514203662998409 := rfl
  have hBridge19 : (q11EdgeS002G013082P08LogP0 * (q11EdgeS002G013082P08LogY ^ 2)) = q11EdgeS002G013082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 0 q11EdgeS002G013082P08LogP0 q11EdgeS002G013082P08LogP1 q11EdgeS002G013082P08LogP0_exact hBridge19
theorem q11EdgeS002G013082P08LogP2_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P08LogP2 := by
  have hBridge1 : q11EdgeS002G013082P08LogP2 = N3.frac (17986134660006819977834776196807392184472088401) (11284165917996621981444479894454843372944336531281) := rfl
  have hBridge2 : q11EdgeS002G013082P08LogP1 = N3.frac (134112395623994503224201) (3359191259514203662998409) := rfl
  have hBridge3 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt4 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge8 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge10 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge9.trans hBridge8
  have hInt11 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11284165917996621981444479894454843372944336531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134112395623994503224201 : Int) * (134112395623994503224201 : Int) * (11284165917996621981444479894454843372944336531281 : Int) = (17986134660006819977834776196807392184472088401 : Int) * 3359191259514203662998409 * 3359191259514203662998409 := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogP1 * (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (17986134660006819977834776196807392184472088401) (11284165917996621981444479894454843372944336531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11284165917996621981444479894454843372944336531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11284165917996621981444479894454843372944336531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17986134660006819977834776196807392184472088401 : Int) * 11284165917996621981444479894454843372944336531281 = (17986134660006819977834776196807392184472088401 : Int) * 11284165917996621981444479894454843372944336531281 := rfl
  have hBridge19 : (q11EdgeS002G013082P08LogP1 * (q11EdgeS002G013082P08LogY ^ 2)) = q11EdgeS002G013082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 1 q11EdgeS002G013082P08LogP1 q11EdgeS002G013082P08LogP2 q11EdgeS002G013082P08LogP1_exact hBridge19
theorem q11EdgeS002G013082P08LogP3_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P08LogP3 := by
  have hBridge1 : q11EdgeS002G013082P08LogP3 = N3.frac (2412163607269274505655807735630501954457427117085989649304886394592601) (37905671522642322800511224591763489395894748052380690556462049842881731929) := rfl
  have hBridge2 : q11EdgeS002G013082P08LogP2 = N3.frac (17986134660006819977834776196807392184472088401) (11284165917996621981444479894454843372944336531281) := rfl
  have hBridge3 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt4 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge8 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge10 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge9.trans hBridge8
  have hInt11 : (11284165917996621981444479894454843372944336531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17986134660006819977834776196807392184472088401 : Int) * (134112395623994503224201 : Int) * (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) = (2412163607269274505655807735630501954457427117085989649304886394592601 : Int) * 11284165917996621981444479894454843372944336531281 * 3359191259514203662998409 := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogP2 * (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (2412163607269274505655807735630501954457427117085989649304886394592601) (37905671522642322800511224591763489395894748052380690556462049842881731929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2412163607269274505655807735630501954457427117085989649304886394592601 : Int) * 37905671522642322800511224591763489395894748052380690556462049842881731929 = (2412163607269274505655807735630501954457427117085989649304886394592601 : Int) * 37905671522642322800511224591763489395894748052380690556462049842881731929 := rfl
  have hBridge19 : (q11EdgeS002G013082P08LogP2 * (q11EdgeS002G013082P08LogY ^ 2)) = q11EdgeS002G013082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 2 q11EdgeS002G013082P08LogP2 q11EdgeS002G013082P08LogP3 q11EdgeS002G013082P08LogP2_exact hBridge19
theorem q11EdgeS002G013082P08LogP4_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P08LogP4 := by
  have hBridge1 : q11EdgeS002G013082P08LogP4 = N3.frac (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801) (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961) := rfl
  have hBridge2 : q11EdgeS002G013082P08LogP3 = N3.frac (2412163607269274505655807735630501954457427117085989649304886394592601) (37905671522642322800511224591763489395894748052380690556462049842881731929) := rfl
  have hBridge3 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt4 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge8 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge10 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge9.trans hBridge8
  have hInt11 : (37905671522642322800511224591763489395894748052380690556462049842881731929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2412163607269274505655807735630501954457427117085989649304886394592601 : Int) * (134112395623994503224201 : Int) * (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 : Int) = (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801 : Int) * 37905671522642322800511224591763489395894748052380690556462049842881731929 * 3359191259514203662998409 := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogP3 * (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801) (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801 : Int) * 127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 = (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801 : Int) * 127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 := rfl
  have hBridge19 : (q11EdgeS002G013082P08LogP3 * (q11EdgeS002G013082P08LogY ^ 2)) = q11EdgeS002G013082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 3 q11EdgeS002G013082P08LogP3 q11EdgeS002G013082P08LogP4 q11EdgeS002G013082P08LogP3_exact hBridge19
theorem q11EdgeS002G013082P08LogP5_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P08LogP5 := by
  have hBridge1 : q11EdgeS002G013082P08LogP5 = N3.frac (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001) (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049) := rfl
  have hBridge2 : q11EdgeS002G013082P08LogP4 = N3.frac (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801) (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961) := rfl
  have hBridge3 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt4 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge8 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge10 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge9.trans hBridge8
  have hInt11 : (127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323501040007898645679429046325578502665314685058632530089592936140671616018471783026358736801 : Int) * (134112395623994503224201 : Int) * (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 : Int) = (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001 : Int) * 127332400464876546480290868279496522996153680660269730757018562207881593937701038523375831091500961 * 3359191259514203662998409 := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogP4 * (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001) (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001 : Int) * 427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 = (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001 : Int) * 427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 := rfl
  have hBridge19 : (q11EdgeS002G013082P08LogP4 * (q11EdgeS002G013082P08LogY ^ 2)) = q11EdgeS002G013082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 4 q11EdgeS002G013082P08LogP4 q11EdgeS002G013082P08LogP5 q11EdgeS002G013082P08LogP4_exact hBridge19
theorem q11EdgeS002G013082P08LogP6_exact : (q11EdgeS002G013082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P08LogP6 := by
  have hBridge1 : q11EdgeS002G013082P08LogP6 = N3.frac (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201) (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041) := rfl
  have hBridge2 : q11EdgeS002G013082P08LogP5 = N3.frac (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001) (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049) := rfl
  have hBridge3 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hInt4 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge8 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge10 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge9.trans hBridge8
  have hInt11 : (427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43385499462312977041565719791208592098626241415252162153054022418626088870783564060913174373570696491140460052521001 : Int) * (134112395623994503224201 : Int) * (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 : Int) = (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201 : Int) * 427733886694575618188120137695820792158889411843608706679616280686815809767164385703518087166099538501928290366953564971049 * 3359191259514203662998409 := rfl
  have hBridge15 : (q11EdgeS002G013082P08LogP5 * (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201) (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201 : Int) * 1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 = (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201 : Int) * 1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 := rfl
  have hBridge19 : (q11EdgeS002G013082P08LogP5 * (q11EdgeS002G013082P08LogY ^ 2)) = q11EdgeS002G013082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08LogY ^ 2) 5 q11EdgeS002G013082P08LogP5 q11EdgeS002G013082P08LogP6 q11EdgeS002G013082P08LogP5_exact hBridge19
def q11EdgeS002G013082P08LogPositive : QI := ⟨((79186280099 : Rat) / 274877906944), ((316745124105 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P08LogPositive_exact : logPos q11EdgeS002G013082P08LogArgument q11EdgeS002G013082P08LogK = q11EdgeS002G013082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P08LogArgument q11EdgeS002G013082P08LogK q11EdgeS002G013082P08LogDown q11EdgeS002G013082P08LogUp q11EdgeS002G013082P08LogY q11EdgeS002G013082P08LogH0 q11EdgeS002G013082P08LogP6 q11EdgeS002G013082P08LogPositive
    q11EdgeS002G013082P08LogDown_exact q11EdgeS002G013082P08LogUp_exact q11EdgeS002G013082P08LogY_exact q11EdgeS002G013082P08LogH0_exact q11EdgeS002G013082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P08LogDown = N3.frac (733298034877) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P08LogUp = N3.frac (366649017439) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G013082P08LogY = N3.frac (-366213592899) (1832809662653) := rfl
  have hBridge7 : q11EdgeS002G013082P08LogH0 = N3.frac (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084) (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245) := rfl
  have hBridge8 : q11EdgeS002G013082P08LogP6 = N3.frac (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201) (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733298034877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733298034876 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832809662653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832809662652 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366213592899 : Int) * 1 < (0 : Int) * 1832809662653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366213592898 rfl
  have hBridge16 : q11EdgeS002G013082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082P08LogY) = N3.frac (366213592899) (1832809662653) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366213592899) (1832809662653))
  have hInt18 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366213592899 : Int) * (2167832697865247165978040284861716200253113723331378715162869549492661276009355467799931477218248313283992421070944464125084 : Int) * (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) = (-793889801089164492001495528054170529069966949833227642867048787678548988520591978600263809178099280774877414263476245582541222190178516 : Int) * 1832809662653 * 2138669433472878090940600688479103960794447059218043533398081403434079048835821928517590435830497692509641451834767824855245 := rfl
  have hBridge22 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0) = N3.frac (-793889801089164492001495528054170529069966949833227642867048787678548988520591978600263809178099280774877414263476245582541222190178516) (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-793889801089164492001495528054170529069966949833227642867048787678548988520591978600263809178099280774877414263476245582541222190178516 : Int) * (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) = (-1587779602178328984002991056108341058139933899666455285734097575357097977041183957200527618356198561549754828526952491165082444380357032 : Int) * 1 * 3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) = N3.frac (-1587779602178328984002991056108341058139933899666455285734097575357097977041183957200527618356198561549754828526952491165082444380357032) (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2633454113955622216058061053787877104330864362222366682247143927593491646613104968643782311593159060185448169973461952201191605457969382366369864552444172001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366213592899 : Int) * (5818533268234318774744218935550127659573386584868423047046823004856942046081938450881800729968914623654321079127376229581773200292763945201 : Int) * (2633454113955622216058061053787877104330864362222366682247143927593491646613104968643782311593159060185448169973461952201191605457969382366369864552444172001773 : Int) = (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * 1832809662653 * 1436839933582457150658951804678767333929315183393290005196036310616350262224135005357376904255315924729518842489104113013894958209739061630618061041 := rfl
  have hBridge32 : ((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) = N3.frac (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699) (2633454113955622216058061053787877104330864362222366682247143927593491646613104968643782311593159060185448169973461952201191605457969382366369864552444172001773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832809662653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366213592899 : Int) * (-366213592899 : Int) * (3359191259514203662998409 : Int) = (134112395623994503224201 : Int) * 1832809662653 * 1832809662653 := rfl
  have hBridge37 : (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) = N3.frac (134112395623994503224201) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082P08LogY ^ 2) = (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogY) := pow_two q11EdgeS002G013082P08LogY
  have hBridge39 : (q11EdgeS002G013082P08LogY ^ 2) = N3.frac (134112395623994503224201) (3359191259514203662998409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3359191259514203662998409 - (134112395623994503224201 : Int) * 1) * (3359191259514203662998409 : Int) = (3225078863890209159774208 : Int) * 1 * 3359191259514203662998409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2)) = N3.frac (3225078863890209159774208) (3359191259514203662998409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2633454113955622216058061053787877104330864362222366682247143927593491646613104968643782311593159060185448169973461952201191605457969382366369864552444172001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3359191259514203662998409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2528316057589183588989680430839841611318319236428399342059105108350263312667379450784622298719369085135036006483650550044689915520894911544671783010269581541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3225078863890209159774208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * 3359191259514203662998409 * (2528316057589183588989680430839841611318319236428399342059105108350263312667379450784622298719369085135036006483650550044689915520894911544671783010269581541376 : Int) = (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * 2633454113955622216058061053787877104330864362222366682247143927593491646613104968643782311593159060185448169973461952201191605457969382366369864552444172001773 * (3225078863890209159774208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))) = N3.frac (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699) (2528316057589183588989680430839841611318319236428399342059105108350263312667379450784622298719369085135036006483650550044689915520894911544671783010269581541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2528316057589183588989680430839841611318319236428399342059105108350263312667379450784622298719369085135036006483650550044689915520894911544671783010269581541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * (1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 : Int) = (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * 1 * 2528316057589183588989680430839841611318319236428399342059105108350263312667379450784622298719369085135036006483650550044689915520894911544671783010269581541376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2)))) = N3.frac (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699) (1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G013082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G013082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G013082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366649017439 : Int) * 1099511627776 - (733298034877 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G013082P08LogUp - q11EdgeS002G013082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733298034877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733298034877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733298034877 : Int) = (1 : Int) * 1099511627776 * (733298034877 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082P08LogUp - q11EdgeS002G013082P08LogDown) / q11EdgeS002G013082P08LogDown) = N3.frac (1) (733298034877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1587779602178328984002991056108341058139933899666455285734097575357097977041183957200527618356198561549754828526952491165082444380357032 : Int) * 1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 - (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * 3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985) * (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) = (-2560357228404796622077307955049341696682343207577886707645628462997146358867833966642745561200603110721670339849655008649527527180685460789839552554362566153823 : Int) * 3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 * 1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) = N3.frac (-2560357228404796622077307955049341696682343207577886707645628462997146358867833966642745561200603110721670339849655008649527527180685460789839552554362566153823) (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2560357228404796622077307955049341696682343207577886707645628462997146358867833966642745561200603110721670339849655008649527527180685460789839552554362566153823 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440) * (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 : Int) = (173652709846606319320272887594063217431444348874056746226824751265775145455129685084622075894916034921111325354505549260863877163397906451647272436861355776560333310234283473 : Int) * 6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogK : Rat) * L2.lo)) = N3.frac (173652709846606319320272887594063217431444348874056746226824751265775145455129685084622075894916034921111325354505549260863877163397906451647272436861355776560333310234283473) (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1587779602178328984002991056108341058139933899666455285734097575357097977041183957200527618356198561549754828526952491165082444380357032 : Int) * 1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 + (2130825973562450784314771876117281569330487854805752591231314364091988074197887105848002480092877128911831335373787324706069051802562643043344158727699 : Int) * 3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985) * (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) = (-2560357207096536886452800111901622935509527514273008159588102550684002717947953224663874502720578309792899050731341654911654280119994942764213122120920978876833 : Int) * 3919774002889708320081837003312566074023386652481090282418005715785447217220517901188304807070913719697690874287265964969520177007664985 * 1264158028794591794494840215419920805659159618214199671029552554175131656333689725392311149359684542567518003241825275022344957760447455772335891505134790770688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) = N3.frac (-2560357207096536886452800111901622935509527514273008159588102550684002717947953224663874502720578309792899050731341654911654280119994942764213122120920978876833) (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733298034877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2560357207096536886452800111901622935509527514273008159588102550684002717947953224663874502720578309792899050731341654911654280119994942764213122120920978876833 : Int) * 733298034877 + (1 : Int) * 6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440) * (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) = (-2560357207087917212263937490856000873443438495416678144452579120273041443912323366487517980528815709506665878774124736736022175350050381716118375367948521630113 : Int) * 6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 * 733298034877 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogUp - q11EdgeS002G013082P08LogDown) / q11EdgeS002G013082P08LogDown)) = N3.frac (-2560357207087917212263937490856000873443438495416678144452579120273041443912323366487517980528815709506665878774124736736022175350050381716118375367948521630113) (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2560357207087917212263937490856000873443438495416678144452579120273041443912323366487517980528815709506665878774124736736022175350050381716118375367948521630113 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440) * (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 : Int) = (173652711879542359227698887649120150091678696526330703214334015335825948955367947540190698384221135347019034173163299831766028447314780903173237362171136069316574103226462767 : Int) * 6320790143972958972474201077099604028295798091070998355147762770875658281668448626961555746798422712837590016209126375111724788802237278861679457525673953853440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogUp - q11EdgeS002G013082P08LogDown) / q11EdgeS002G013082P08LogDown)) + ((q11EdgeS002G013082P08LogK : Rat) * L2.hi)) = N3.frac (173652711879542359227698887649120150091678696526330703214334015335825948955367947540190698384221135347019034173163299831766028447314780903173237362171136069316574103226462767) (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316745120396 : Int) * 602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 ≤ (173652709846606319320272887594063217431444348874056746226824751265775145455129685084622075894916034921111325354505549260863877163397906451647272436861355776560333310234283473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332910977154557209382617760407542172967592438857889319234562238933540676180417466631643698284284302780098782578332447654738529403443784564991341508457200208811421319244546048 rfl
  have hInt115 : (173652709846606319320272887594063217431444348874056746226824751265775145455129685084622075894916034921111325354505549260863877163397906451647272436861355776560333310234283473 : Int) * 1099511627776 < ((316745120396 : Int)+1) * 602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269886544815520207273323351834165059345162963809251484593463843188847999668395459371007110698414396488012447910361397627980585739591844598910889472003343791188578680755453951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogK : Rat) * L2.lo))) = N3.frac (316745120396) 1099511627776 := root129_rdn_cert (316745120396 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316745124105 : Int)-1) * 602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 < (173652711879542359227698887649120150091678696526330703214334015335825948955367947540190698384221135347019034173163299831766028447314780903173237362171136069316574103226462767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396513915216753919953287217765010290047781824328708962455239576680020985142250837688336110826443222172669460152771798331910536298871746971957656702100184094255530502827016191 rfl
  have hInt119 : (173652711879542359227698887649120150091678696526330703214334015335825948955367947540190698384221135347019034173163299831766028447314780903173237362171136069316574103226462767 : Int) * 1099511627776 ≤ (316745124105 : Int) * 602797521970077416655941112241707232312755402667140803828026082122388675848812926002650808982698699268111230488693845282719115143035629163902230980460544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206283606753323496702653894476696942264973578338431841372786505442367690706562088314314698156255477095441770335922046950808578844163882191944574278360359905744469497172983808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogUp - q11EdgeS002G013082P08LogDown) / q11EdgeS002G013082P08LogDown)) + ((q11EdgeS002G013082P08LogK : Rat) * L2.hi))) = N3.frac (316745124105) 1099511627776 := root129_rup_cert (316745124105 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082P08LogPositive.lo = N3.frac (79186280099) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G013082P08LogPositive.hi = N3.frac (316745124105) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316745120396 : Int) * 274877906944 = (79186280099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogK : Rat) * L2.lo))) = q11EdgeS002G013082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316745124105 : Int) * 1099511627776 = (316745124105 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082P08LogY * q11EdgeS002G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P08LogY) * q11EdgeS002G013082P08LogP6) / ((1 : Rat) - (q11EdgeS002G013082P08LogY ^ 2))))) + ((q11EdgeS002G013082P08LogUp - q11EdgeS002G013082P08LogDown) / q11EdgeS002G013082P08LogDown)) + ((q11EdgeS002G013082P08LogK : Rat) * L2.hi))) = q11EdgeS002G013082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082P08LogValue : QI := ⟨((79186280099 : Rat) / 274877906944), ((316745124105 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P08LogValue_exact : logI q11EdgeS002G013082P08LogArgument = q11EdgeS002G013082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P08LogArgument q11EdgeS002G013082P08LogK q11EdgeS002G013082P08LogPositive q11EdgeS002G013082P08LogValue q11EdgeS002G013082P08LogK_exact q11EdgeS002G013082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P08LogArgument = N3.frac (8225486609276338730314223721900548455601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (8225486609276338730314223721900548455601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8225486609276338730314223721900548455600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P08LogPositive.lo = N3.frac (79186280099) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G013082P08LogPositive.hi = N3.frac (316745124105) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P08LogValue.lo = N3.frac (79186280099) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G013082P08LogValue.hi = N3.frac (316745124105) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79186280099 : Int) * 274877906944 = (79186280099 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G013082P08LogPositive.lo = q11EdgeS002G013082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316745124105 : Int) * 1099511627776 = (316745124105 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P08LogPositive.hi = q11EdgeS002G013082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P08AtanMagnitude : Rat := ((89779236979396192199 : Rat) / 12852051068750000000)
def q11EdgeS002G013082P08AtanReduced : Rat := ((12852051068750000000 : Rat) / 89779236979396192199)
def q11EdgeS002G013082P08AtanRatio : Rat := ((-38371032704396192199 : Rat) / 371968998986334768796)
def q11EdgeS002G013082P08AtanDown : Rat := ((-113421808655 : Rat) / 1099511627776)
def q11EdgeS002G013082P08AtanUp : Rat := ((-56710904327 : Rat) / 549755813888)
def q11EdgeS002G013082P08AtanIndex : Nat := 1
theorem q11EdgeS002G013082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P08AtanArgument = q11EdgeS002G013082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P08AtanArgument = N3.frac (89779236979396192199) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (89779236979396192199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89779236979396192199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P08AtanMagnitude = N3.frac (89779236979396192199) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89779236979396192199 : Int) * 12852051068750000000 = (89779236979396192199 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082P08AtanArgument = q11EdgeS002G013082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P08AtanMagnitude = q11EdgeS002G013082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P08AtanMagnitude = N3.frac (89779236979396192199) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (89779236979396192199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76927185910646192198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (89779236979396192199 : Int) = (12852051068750000000 : Int) * 1 * (89779236979396192199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P08AtanMagnitude) = N3.frac (12852051068750000000) (89779236979396192199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P08AtanReduced = N3.frac (12852051068750000000) (89779236979396192199) := rfl
  have hInt14 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 89779236979396192199 = (12852051068750000000 : Int) * 89779236979396192199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P08AtanMagnitude) = q11EdgeS002G013082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P08AtanIndex_exact : atIdx q11EdgeS002G013082P08AtanReduced = q11EdgeS002G013082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P08AtanReduced = N3.frac (12852051068750000000) (89779236979396192199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (89779236979396192199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89779236979396192198 rfl
  have hInt12 : (1 : Int) * 89779236979396192199 ≤ (12852051068750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13037171570603807801 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G013082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (89779236979396192199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89779236979396192198 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (12852051068750000000 : Int) * 8 < (3 : Int) * 89779236979396192199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166521302388188576596 rfl
  have hBridge25 : q11EdgeS002G013082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G013082P08AtanIndex]
theorem q11EdgeS002G013082P08AtanRatio_exact : (q11EdgeS002G013082P08AtanReduced - (q11EdgeS002G013082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P08AtanReduced * ((q11EdgeS002G013082P08AtanIndex : Rat) / 4)) = q11EdgeS002G013082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P08AtanReduced = N3.frac (12852051068750000000) (89779236979396192199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G013082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G013082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G013082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359116947917584768796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 4 - (1 : Int) * 89779236979396192199) * (359116947917584768796 : Int) = (-38371032704396192199 : Int) * 89779236979396192199 * 4 := rfl
  have hBridge16 : (q11EdgeS002G013082P08AtanReduced - ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-38371032704396192199) (359116947917584768796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (1 : Int) * (89779236979396192199 : Int) = (3213012767187500000 : Int) * 89779236979396192199 * 4 := rfl
  have hBridge22 : (q11EdgeS002G013082P08AtanReduced * ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3213012767187500000) (89779236979396192199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 89779236979396192199 + (3213012767187500000 : Int) * 1) * (89779236979396192199 : Int) = (92992249746583692199 : Int) * 1 * 89779236979396192199 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P08AtanReduced * ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (92992249746583692199) (89779236979396192199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (359116947917584768796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89779236979396192199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371968998986334768796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92992249746583692199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-38371032704396192199 : Int) * 89779236979396192199 * (371968998986334768796 : Int) = (-38371032704396192199 : Int) * 359116947917584768796 * (92992249746583692199 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P08AtanReduced - ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P08AtanReduced * ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-38371032704396192199) (371968998986334768796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P08AtanRatio = N3.frac (-38371032704396192199) (371968998986334768796) := rfl
  have hInt35 : (371968998986334768796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (371968998986334768796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-38371032704396192199 : Int) * 371968998986334768796 = (-38371032704396192199 : Int) * 371968998986334768796 := rfl
  have hBridge38 : ((q11EdgeS002G013082P08AtanReduced - ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P08AtanReduced * ((q11EdgeS002G013082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P08AtanDown_exact : rdn q11EdgeS002G013082P08AtanRatio = q11EdgeS002G013082P08AtanDown := by
  have hBridge1 : q11EdgeS002G013082P08AtanRatio = N3.frac (-38371032704396192199) (371968998986334768796) := rfl
  have hInt2 : 0 < (371968998986334768796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113421808655 : Int) * 371968998986334768796 ≤ (-38371032704396192199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363162390214933809956 rfl
  have hInt4 : (-38371032704396192199 : Int) * 1099511627776 < ((-113421808655 : Int)+1) * 371968998986334768796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8806608771400958839 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P08AtanRatio) = N3.frac (-113421808655) 1099511627776 := root129_rdn_cert (-113421808655 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113421808655 : Int) * 1099511627776 = (-113421808655 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P08AtanRatio) = q11EdgeS002G013082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P08AtanUp_exact : rup q11EdgeS002G013082P08AtanRatio = q11EdgeS002G013082P08AtanUp := by
  have hBridge1 : q11EdgeS002G013082P08AtanRatio = N3.frac (-38371032704396192199) (371968998986334768796) := rfl
  have hInt2 : 0 < (371968998986334768796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113421808654 : Int)-1) * 371968998986334768796 < (-38371032704396192199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363162390214933809955 rfl
  have hInt4 : (-38371032704396192199 : Int) * 1099511627776 ≤ (-113421808654 : Int) * 371968998986334768796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8806608771400958840 rfl
  have hBridge5 : (rup q11EdgeS002G013082P08AtanRatio) = N3.frac (-113421808654) 1099511627776 := root129_rup_cert (-113421808654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P08AtanUp = N3.frac (-56710904327) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113421808654 : Int) * 549755813888 = (-56710904327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P08AtanRatio) = q11EdgeS002G013082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P08AtanH0 : Rat := ((1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G013082P08AtanH1 : Rat := ((490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G013082P08AtanH2 : Rat := ((1215194631602788951564601180775398516442308924078612247563195115156877649893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G013082P08AtanH3 : Rat := ((143501566274695220758219930992496378093893537987199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G013082P08AtanH4 : Rat := ((13182403455653778025586711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G013082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P08AtanP1 : Rat := ((12864506678571432909025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G013082P08AtanP2 : Rat := ((165495532083009000632688693507416773926450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G013082P08AtanP3 : Rat := ((2129018377755602132302163973728053696344210143687646202036779390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G013082P08AtanP4 : Rat := ((27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G013082P08AtanP5 : Rat := ((352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G013082P08AtanP6 : Rat := ((4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G013082P08AtanH6_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 6 0 = q11EdgeS002G013082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P08AtanH5_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 5 1 = q11EdgeS002G013082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12864506678571432909025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH6)) = q11EdgeS002G013082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P08AtanDown ^ 2) 5 0 q11EdgeS002G013082P08AtanH6 q11EdgeS002G013082P08AtanH5 q11EdgeS002G013082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c60a49522cc7fc3b : q11EdgeS002G013082P08AtanH4 = N3.frac (13182403455653778025586711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanH4_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 4 2 = q11EdgeS002G013082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH4 = N3.frac (13182403455653778025586711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c60a49522cc7fc3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12864506678571432909025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12864506678571432909025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH5) = N3.frac (-12864506678571432909025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12864506678571432909025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182403455653778025586711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH5)) = N3.frac (13182403455653778025586711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182403455653778025586711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182403455653778025586711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH5)) = q11EdgeS002G013082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P08AtanDown ^ 2) 4 1 q11EdgeS002G013082P08AtanH5 q11EdgeS002G013082P08AtanH4 q11EdgeS002G013082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0424b32dc91ff00 : q11EdgeS002G013082P08AtanH3 = N3.frac (143501566274695220758219930992496378093893537987199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanH3_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 3 3 = q11EdgeS002G013082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH3 = N3.frac (143501566274695220758219930992496378093893537987199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0424b32dc91ff00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P08AtanH4 = N3.frac (13182403455653778025586711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c60a49522cc7fc3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12864506678571432909025 : Int) * (13182403455653778025586711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-169585117294881163420695349487948693149111966775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH4) = N3.frac (-169585117294881163420695349487948693149111966775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-169585117294881163420695349487948693149111966775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143501566274695220758219930992496378093893537987199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH4)) = N3.frac (143501566274695220758219930992496378093893537987199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143501566274695220758219930992496378093893537987199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143501566274695220758219930992496378093893537987199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH4)) = q11EdgeS002G013082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P08AtanDown ^ 2) 3 2 q11EdgeS002G013082P08AtanH4 q11EdgeS002G013082P08AtanH3 q11EdgeS002G013082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_11964c5d080d38ab : q11EdgeS002G013082P08AtanH2 = N3.frac (1215194631602788951564601180775398516442308924078612247563195115156877649893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanH2_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 2 4 = q11EdgeS002G013082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH2 = N3.frac (1215194631602788951564601180775398516442308924078612247563195115156877649893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11964c5d080d38ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P08AtanH3 = N3.frac (143501566274695220758219930992496378093893537987199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0424b32dc91ff00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12864506678571432909025 : Int) * (143501566274695220758219930992496378093893537987199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1846076857726277767324797447888803005227483291238338083015596467781570975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH3) = N3.frac (-1846076857726277767324797447888803005227483291238338083015596467781570975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1846076857726277767324797447888803005227483291238338083015596467781570975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215194631602788951564601180775398516442308924078612247563195115156877649893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH3)) = N3.frac (1215194631602788951564601180775398516442308924078612247563195115156877649893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215194631602788951564601180775398516442308924078612247563195115156877649893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215194631602788951564601180775398516442308924078612247563195115156877649893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH3)) = q11EdgeS002G013082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P08AtanDown ^ 2) 2 3 q11EdgeS002G013082P08AtanH3 q11EdgeS002G013082P08AtanH2 q11EdgeS002G013082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43ba853ff57df3eb : q11EdgeS002G013082P08AtanH1 = N3.frac (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanH1_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 1 5 = q11EdgeS002G013082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH1 = N3.frac (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43ba853ff57df3eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P08AtanH2 = N3.frac (1215194631602788951564601180775398516442308924078612247563195115156877649893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11964c5d080d38ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12864506678571432909025 : Int) * (1215194631602788951564601180775398516442308924078612247563195115156877649893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3126575890803646102839155065477497862165562366990520027564654410072532319371041790033672493996865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH2) = N3.frac (-3126575890803646102839155065477497862165562366990520027564654410072532319371041790033672493996865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3126575890803646102839155065477497862165562366990520027564654410072532319371041790033672493996865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH2)) = N3.frac (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH2)) = q11EdgeS002G013082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P08AtanDown ^ 2) 1 4 q11EdgeS002G013082P08AtanH2 q11EdgeS002G013082P08AtanH1 q11EdgeS002G013082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a53cc7d8e8aaaad : q11EdgeS002G013082P08AtanH0 = N3.frac (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanH0_exact : hsum (-q11EdgeS002G013082P08AtanDown ^ 2) 0 6 = q11EdgeS002G013082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge8 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (-12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P08AtanH0 = N3.frac (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a53cc7d8e8aaaad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P08AtanH1 = N3.frac (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43ba853ff57df3eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12864506678571432909025 : Int) * (490286429406926582930410859059689040611059182297396269830201956996860224335956925265270569588352191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6307293045518348406175471668425614049875311435906362607369561935027033328092459771379030128657648553519022287259362423775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH1) = N3.frac (-6307293045518348406175471668425614049875311435906362607369561935027033328092459771379030128657648553519022287259362423775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6307293045518348406175471668425614049875311435906362607369561935027033328092459771379030128657648553519022287259362423775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH1)) = N3.frac (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P08AtanDown ^ 2)) * q11EdgeS002G013082P08AtanH1)) = q11EdgeS002G013082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P08AtanDown ^ 2) 0 5 q11EdgeS002G013082P08AtanH1 q11EdgeS002G013082P08AtanH0 q11EdgeS002G013082P08AtanH1_exact hBridge33
theorem q11EdgeS002G013082P08AtanP0_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bf712b0184fd59f : q11EdgeS002G013082P08AtanP1 = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanP1_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP1 = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bf712b0184fd59f
  have hBridge2 : q11EdgeS002G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge10 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12864506678571432909025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08AtanP0 * (q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12864506678571432909025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12864506678571432909025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P08AtanP0 * (q11EdgeS002G013082P08AtanDown ^ 2)) = q11EdgeS002G013082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08AtanDown ^ 2) 0 q11EdgeS002G013082P08AtanP0 q11EdgeS002G013082P08AtanP1 q11EdgeS002G013082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_61ce5fd0760d670a : q11EdgeS002G013082P08AtanP2 = N3.frac (165495532083009000632688693507416773926450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanP2_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP2 = N3.frac (165495532083009000632688693507416773926450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61ce5fd0760d670a
  have hBridge2 : q11EdgeS002G013082P08AtanP1 = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bf712b0184fd59f
  have hBridge3 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge10 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12864506678571432909025 : Int) * (12864506678571432909025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (165495532083009000632688693507416773926450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08AtanP1 * (q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (165495532083009000632688693507416773926450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165495532083009000632688693507416773926450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (165495532083009000632688693507416773926450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P08AtanP1 * (q11EdgeS002G013082P08AtanDown ^ 2)) = q11EdgeS002G013082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08AtanDown ^ 2) 1 q11EdgeS002G013082P08AtanP1 q11EdgeS002G013082P08AtanP2 q11EdgeS002G013082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c0cc600771ab59e4 : q11EdgeS002G013082P08AtanP3 = N3.frac (2129018377755602132302163973728053696344210143687646202036779390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanP3_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP3 = N3.frac (2129018377755602132302163973728053696344210143687646202036779390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0cc600771ab59e4
  have hBridge2 : q11EdgeS002G013082P08AtanP2 = N3.frac (165495532083009000632688693507416773926450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61ce5fd0760d670a
  have hBridge3 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge10 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165495532083009000632688693507416773926450625 : Int) * (12864506678571432909025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2129018377755602132302163973728053696344210143687646202036779390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08AtanP2 * (q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (2129018377755602132302163973728053696344210143687646202036779390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2129018377755602132302163973728053696344210143687646202036779390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2129018377755602132302163973728053696344210143687646202036779390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P08AtanP2 * (q11EdgeS002G013082P08AtanDown ^ 2)) = q11EdgeS002G013082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08AtanDown ^ 2) 2 q11EdgeS002G013082P08AtanP2 q11EdgeS002G013082P08AtanP3 q11EdgeS002G013082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fc8a829352c74bc : q11EdgeS002G013082P08AtanP4 = N3.frac (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanP4_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP4 = N3.frac (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fc8a829352c74bc
  have hBridge2 : q11EdgeS002G013082P08AtanP3 = N3.frac (2129018377755602132302163973728053696344210143687646202036779390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0cc600771ab59e4
  have hBridge3 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge10 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2129018377755602132302163973728053696344210143687646202036779390625 : Int) * (12864506678571432909025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08AtanP3 * (q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P08AtanP3 * (q11EdgeS002G013082P08AtanDown ^ 2)) = q11EdgeS002G013082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08AtanDown ^ 2) 3 q11EdgeS002G013082P08AtanP3 q11EdgeS002G013082P08AtanP4 q11EdgeS002G013082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68445bc851e1636c : q11EdgeS002G013082P08AtanP5 = N3.frac (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanP5_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP5 = N3.frac (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68445bc851e1636c
  have hBridge2 : q11EdgeS002G013082P08AtanP4 = N3.frac (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fc8a829352c74bc
  have hBridge3 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge10 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27388771139438261447880798030827481812372650978058440122326830582492952820977010562890625 : Int) * (12864506678571432909025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08AtanP4 * (q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P08AtanP4 * (q11EdgeS002G013082P08AtanDown ^ 2)) = q11EdgeS002G013082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08AtanDown ^ 2) 4 q11EdgeS002G013082P08AtanP4 q11EdgeS002G013082P08AtanP5 q11EdgeS002G013082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_882f9470ebddb719 : q11EdgeS002G013082P08AtanP6 = N3.frac (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanP6_exact : (q11EdgeS002G013082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P08AtanP6 = N3.frac (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_882f9470ebddb719
  have hBridge2 : q11EdgeS002G013082P08AtanP5 = N3.frac (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68445bc851e1636c
  have hBridge3 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113421808655 : Int) * (-113421808655 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12864506678571432909025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P08AtanDown ^ 2) = (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanDown) := pow_two q11EdgeS002G013082P08AtanDown
  have hBridge10 : (q11EdgeS002G013082P08AtanDown ^ 2) = N3.frac (12864506678571432909025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352343029241168028731801644859100422481385751091755417613679594812610219104959974137835957484694492556650390625 : Int) * (12864506678571432909025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P08AtanP5 * (q11EdgeS002G013082P08AtanDown ^ 2)) = N3.frac (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P08AtanP5 * (q11EdgeS002G013082P08AtanDown ^ 2)) = q11EdgeS002G013082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P08AtanDown ^ 2) 5 q11EdgeS002G013082P08AtanP5 q11EdgeS002G013082P08AtanP6 q11EdgeS002G013082P08AtanP5_exact hBridge19
def q11EdgeS002G013082P08AtanSeries : QI := ⟨((-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395 : Rat) / (9009 * 2 ^ 520)), ((-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G013082P08AtanShifted : QI := ⟨((2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G013082P08AtanPositive : QI := ⟨((21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G013082P08AtanValue : QI := ⟨((1570773978121 : Rat) / 1099511627776), ((1570773978123 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c930ec7b842a216b : q11EdgeS002G013082P08AtanSeries.lo = N3.frac (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_caf8f921de696563 : q11EdgeS002G013082P08AtanSeries.hi = N3.frac (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanSeries_exact : atser q11EdgeS002G013082P08AtanRatio = q11EdgeS002G013082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P08AtanRatio q11EdgeS002G013082P08AtanDown q11EdgeS002G013082P08AtanUp q11EdgeS002G013082P08AtanH0 q11EdgeS002G013082P08AtanP6 q11EdgeS002G013082P08AtanSeries
    q11EdgeS002G013082P08AtanDown_exact q11EdgeS002G013082P08AtanUp_exact q11EdgeS002G013082P08AtanH0_exact q11EdgeS002G013082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P08AtanDown = N3.frac (-113421808655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P08AtanUp = N3.frac (-56710904327) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G013082P08AtanH0 = N3.frac (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a53cc7d8e8aaaad
  have hBridge7 : q11EdgeS002G013082P08AtanP6 = N3.frac (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_882f9470ebddb719
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-113421808655 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113421808654 rfl
  have hBridge11 : q11EdgeS002G013082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-113421808655 : Int) * (1783191872468709304225376514529661614860610802994745531784277372147641768729578488106965199694477868631561875889854650485793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-202252847354297109178668838026314107002618502993695928676452528841176051102332013716872400052490933276061237780971952023161516441938415 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanH0) = N3.frac (-202252847354297109178668838026314107002618502993695928676452528841176051102332013716872400052490933276061237780971952023161516441938415) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G013082P08AtanDown) = N3.frac (113421808655) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-113421808655) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (113421808655 : Int) * (4532719252821095780314319416208319949535524016277078129293406339599946976784853927475487877358148749788575439301664036074746337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) = N3.frac (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) / (13 : Rat)) = N3.frac (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-202252847354297109178668838026314107002618502993695928676452528841176051102332013716872400052490933276061237780971952023161516441938415 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanH0) - (((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) / (13 : Rat))) = N3.frac (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-202252847354297109178668838026314107002618502993695928676452528841176051102332013716872400052490933276061237780971952023161516441938415 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (514109215780308894542238652581731370935237461099335861043202084203269135249037429264250033228488054403547275181505905122764896413892445068359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3178612960343063237261970312244138960477000953327929734861924370674928394834105515192139925298290801178269420737488826064078036172758191691118419603447284916645 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanH0) + (((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) / (13 : Rat))) = N3.frac (-3178612960343063237261970312244138960477000953327929734861924370674928394834105515192139925298290801178269420737488826064078036172758191691118419603447284916645) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-56710904327 : Int) * 1099511627776 - (-113421808655 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G013082P08AtanUp - q11EdgeS002G013082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3178612960343063237261970312244138960477000953327929734861924370674928394834105515192139925298290801178269420737488826064078036172758191691118419603447284916645 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanH0) + (((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P08AtanUp - q11EdgeS002G013082P08AtanDown)) = N3.frac (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G013082P08AtanSeries.lo = N3.frac (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c930ec7b842a216b
  have hBridge53 : q11EdgeS002G013082P08AtanSeries.hi = N3.frac (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caf8f921de696563
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanH0) - (((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) / (13 : Rat))) = q11EdgeS002G013082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G013082P08AtanDown * q11EdgeS002G013082P08AtanH0) + (((-q11EdgeS002G013082P08AtanDown) * q11EdgeS002G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P08AtanUp - q11EdgeS002G013082P08AtanDown)) = q11EdgeS002G013082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_74dffac1090ee0cf : q11EdgeS002G013082P08AtanShifted.lo = N3.frac (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d54ed28964cb348 : q11EdgeS002G013082P08AtanShifted.hi = N3.frac (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanShifted_exact : atanS q11EdgeS002G013082P08AtanReduced = q11EdgeS002G013082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P08AtanReduced q11EdgeS002G013082P08AtanRatio q11EdgeS002G013082P08AtanIndex q11EdgeS002G013082P08AtanSeries q11EdgeS002G013082P08AtanShifted
    q11EdgeS002G013082P08AtanIndex_exact q11EdgeS002G013082P08AtanRatio_exact q11EdgeS002G013082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G013082P08AtanSeries.lo = N3.frac (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c930ec7b842a216b
  have hBridge9 : q11EdgeS002G013082P08AtanSeries.hi = N3.frac (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caf8f921de696563
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3178612960343775792635041820371974503249479233008045973983008050178334272922811246213595091175251051724324105180892142587479603357258343837548074532312031010395 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G013082P08AtanSeries.lo) = N3.frac (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3178612960314939404572173538231622151033794318079440614194655645576838249784840541197112656826626963495770421569309945241605283907093100878223711441122916721061 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G013082P08AtanSeries.hi) = N3.frac (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G013082P08AtanShifted.lo = N3.frac (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74dffac1090ee0cf
  have hBridge21 : q11EdgeS002G013082P08AtanShifted.hi = N3.frac (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d54ed28964cb348
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G013082P08AtanSeries.lo) = q11EdgeS002G013082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G013082P08AtanSeries.hi) = q11EdgeS002G013082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G013082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_63c035cd09b5c375 : q11EdgeS002G013082P08AtanPositive.lo = N3.frac (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d23d29725507efe : q11EdgeS002G013082P08AtanPositive.hi = N3.frac (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P08AtanPositive_exact : atanP q11EdgeS002G013082P08AtanMagnitude = q11EdgeS002G013082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P08AtanMagnitude q11EdgeS002G013082P08AtanReduced q11EdgeS002G013082P08AtanShifted q11EdgeS002G013082P08AtanPositive
    q11EdgeS002G013082P08AtanReduced_exact q11EdgeS002G013082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P08AtanMagnitude = N3.frac (89779236979396192199) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (89779236979396192199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76927185910646192198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P08AtanShifted.lo = N3.frac (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74dffac1090ee0cf
  have hBridge24 : q11EdgeS002G013082P08AtanShifted.hi = N3.frac (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d54ed28964cb348
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2096526675388301727024835823091314646427199562391558393615905651843009041873340817361039265426913938242601085675747328868884022015924234695367326339657844550601209526873941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P08AtanShifted.hi) = N3.frac (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2096526675374551465658605218795360411761349467010999601843667517830554502778794772858645069446911739259348644548780260467707196530937407794226734202760489693422769709028284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P08AtanShifted.lo) = N3.frac (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P08AtanPositive.lo = N3.frac (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c035cd09b5c375
  have hBridge46 : q11EdgeS002G013082P08AtanPositive.hi = N3.frac (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d23d29725507efe
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P08AtanShifted.hi) = q11EdgeS002G013082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P08AtanShifted.lo) = q11EdgeS002G013082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P08AtanValue_exact : atanI q11EdgeS002G013082P08AtanArgument = q11EdgeS002G013082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P08AtanArgument q11EdgeS002G013082P08AtanMagnitude q11EdgeS002G013082P08AtanPositive q11EdgeS002G013082P08AtanValue
    q11EdgeS002G013082P08AtanMagnitude_exact q11EdgeS002G013082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P08AtanArgument = N3.frac (89779236979396192199) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (89779236979396192199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89779236979396192199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P08AtanPositive.lo = N3.frac (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c035cd09b5c375
  have hBridge10 : q11EdgeS002G013082P08AtanPositive.hi = N3.frac (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d23d29725507efe
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1570773978121 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9939363603217064294819531834052859720888671736473391659695778170613755676416479071071096290792902499973620275658159068921525207701790858527320051679891881672957197164899991552 rfl
  have hInt13 : (21064846303072195202948132804774083810502233251540368164271876674829608112311360835247566682272973413244075740322105765541345193443807860711736445638957099592883710205272070377 : Int) * 1099511627776 < ((1570773978121 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4805624390051106758654881155307060660271192359927593684531707796975279009488377461400593840089132775912548792994435270939493924409149894481398300846452310327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P08AtanPositive.lo) = N3.frac (1570773978121) 1099511627776 := root129_rdn_cert (1570773978121 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1570773978123 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10312947948139979398257210278822347981897884099147995567766946635278285452441290418325247955454686012544525938857504879861432259911054934775014860195069478813317128443444330495 rfl
  have hInt17 : (21064846303085945464388088349036378900435455411867726557949914129324067578127044309587906051682499894889686632103483010321952864272057659312182133436409158215105741785749448471 : Int) * 1099511627776 ≤ (1570773978123 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4432040045128191655217202710537572399261979997252989776460539332310749233463566114146442175427349263341643129795089459999586872199885818233703492331274713186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G013082P08AtanPositive.hi) = N3.frac (1570773978123) 1099511627776 := root129_rup_cert (1570773978123 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P08AtanValue.lo = N3.frac (1570773978121) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P08AtanValue.hi = N3.frac (1570773978123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570773978121 : Int) * 1099511627776 = (1570773978121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P08AtanPositive.lo) = q11EdgeS002G013082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570773978123 : Int) * 1099511627776 = (1570773978123 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P08AtanPositive.hi) = q11EdgeS002G013082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P08 : EV := ⟨⟨((-818904646287 : Rat) / 1099511627776), ((-818904644165 : Rat) / 1099511627776)⟩, ⟨((79186280099 : Rat) / 549755813888), ((316745124105 : Rat) / 2199023255552)⟩, ⟨((1570773978121 : Rat) / 1099511627776), ((1570773978123 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P08AtU_exact : edge q11EdgeS002G013082P08U q11EdgeS002G013082Y = q11EdgeS002G013082P08 := by
  refine q11Edge082_exact q11EdgeS002G013082P08U q11EdgeS002G013082Y q11EdgeS002G013082P08LogArgument q11EdgeS002G013082P08AtanArgument q11EdgeS002G013082P08LogValue q11EdgeS002G013082P08AtanValue q11EdgeS002G013082P08
    q11EdgeS002G013082P08LogArgument_exact q11EdgeS002G013082P08AtanArgument_exact q11EdgeS002G013082P08LogValue_exact q11EdgeS002G013082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P08U = N3.frac (89779236979396192199) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (89779236979396192199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89779236979396192199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P08LogValue.lo = N3.frac (79186280099) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G013082P08LogValue.hi = N3.frac (316745124105) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79186280099 : Int) * (549755813888 : Int) = (79186280099 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) = N3.frac (79186280099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316745124105 : Int) * (2199023255552 : Int) = (316745124105 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) = N3.frac (316745124105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P08AtanValue.lo = N3.frac (1570773978121) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P08AtanValue.hi = N3.frac (1570773978123) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79186280099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470569533789 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470569533789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89779236979396192199 : Int) * (-470569533789 : Int) * (43171315807516368855042621440000 : Int) = (-42247373689326614761805268712011 : Int) * 78528165991004005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) - (1 : Rat))) = N3.frac (-42247373689326614761805268712011) (43171315807516368855042621440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1570773978121 : Int) * (1079282895187909221376065536 : Int) = (252345842303433589585234375 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.lo) = N3.frac (252345842303433589585234375) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42247373689326614761805268712011 : Int) * 1079282895187909221376065536 + (252345842303433589585234375 : Int) * 43171315807516368855042621440000) * (43171315807516368855042621440000 : Int) = (-32153539997189271178395893712011 : Int) * 43171315807516368855042621440000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.lo)) = N3.frac (-32153539997189271178395893712011) (43171315807516368855042621440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316745124105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882278131447 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882278131447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89779236979396192199 : Int) * (-1882278131447 : Int) * (172685263230065475420170485760000 : Int) = (-168989494424315269090640597981953 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) - (1 : Rat))) = N3.frac (-168989494424315269090640597981953) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1570773978123 : Int) * (1079282895187909221376065536 : Int) = (252345842303754890861953125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.hi) = N3.frac (252345842303754890861953125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-168989494424315269090640597981953 : Int) * 1079282895187909221376065536 + (252345842303754890861953125 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-128614159655714486552728097981953 : Int) * 172685263230065475420170485760000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.hi)) = N3.frac (-128614159655714486552728097981953) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43171315807516368855042621440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-818904646287 : Int) * 43171315807516368855042621440000 ≤ (-32153539997189271178395893712011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28265795080150306784945020862464 rfl
  have hInt80 : (-32153539997189271178395893712011 : Int) * 1099511627776 < ((-818904646287 : Int)+1) * 43171315807516368855042621440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14905520727366062070097600577535 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.lo))) = N3.frac (-818904646287) 1099511627776 := root129_rdn_cert (-818904646287 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-818904644165 : Int)-1) * 172685263230065475420170485760000 < (-128614159655714486552728097981953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31829091942197114678606374633471 rfl
  have hInt84 : (-128614159655714486552728097981953 : Int) * 1099511627776 ≤ (-818904644165 : Int) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140856171287868360741564111126528 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.hi))) = N3.frac (-818904644165) 1099511627776 := root129_rup_cert (-818904644165 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P08.g.lo = N3.frac (-818904646287) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-818904646287 : Int) * 1099511627776 = (-818904646287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.lo))) = q11EdgeS002G013082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P08.g.hi = N3.frac (-818904644165) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-818904644165 : Int) * 1099511627776 = (-818904644165 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P08AtanValue.hi))) = q11EdgeS002G013082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P08.l.lo = N3.frac (79186280099) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79186280099 : Int) * 549755813888 = (79186280099 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.lo) = q11EdgeS002G013082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P08.l.hi = N3.frac (316745124105) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316745124105 : Int) * 2199023255552 = (316745124105 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P08LogValue.hi) = q11EdgeS002G013082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P08.a.lo = N3.frac (1570773978121) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1570773978121 : Int) * 1099511627776 = (1570773978121 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P08AtanValue.lo = q11EdgeS002G013082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P08.a.hi = N3.frac (1570773978123) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1570773978123 : Int) * 1099511627776 = (1570773978123 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P08AtanValue.hi = q11EdgeS002G013082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P08_exact : edge (q11EdgeS002G013082X - pinnedEdge 8) q11EdgeS002G013082Y = q11EdgeS002G013082P08 := by
  rw [q11EdgeS002G013082P08U_exact]
  exact q11EdgeS002G013082P08AtU_exact

end Li2Lean.P0.Q11Data
end
