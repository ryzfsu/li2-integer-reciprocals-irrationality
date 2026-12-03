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
def q11EdgeS002G013082E2U : Rat := ((30883112486143188449 : Rat) / 78528165991004005000)
def q11EdgeS002G013082E2LogArgument : Rat := ((1118941853505531327376908751359927025601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082E2AtanArgument : Rat := ((30883112486143188449 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082E2U_exact : q11EdgeS002G013082X - 2 = q11EdgeS002G013082E2U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 1 - (2 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (30883112486143188449 : Int) * 78528165991004005000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082X - (2 : Rat)) = N3.frac (30883112486143188449) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082E2U = N3.frac (30883112486143188449) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30883112486143188449 : Int) * 78528165991004005000 = (30883112486143188449 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X - (2 : Rat)) = q11EdgeS002G013082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082E2LogArgument_exact : q11EdgeS002G013082E2U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082E2LogArgument := by
  have hBridge1 : q11EdgeS002G013082E2U = N3.frac (30883112486143188449) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30883112486143188449 : Int) * (30883112486143188449 : Int) * (6166672853910678022690587926040025000000 : Int) = (953766636831773310150346251359927025601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082E2U * q11EdgeS002G013082E2U) = N3.frac (953766636831773310150346251359927025601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2U ^ 2) = (q11EdgeS002G013082E2U * q11EdgeS002G013082E2U) := pow_two q11EdgeS002G013082E2U
  have hBridge8 : (q11EdgeS002G013082E2U ^ 2) = N3.frac (953766636831773310150346251359927025601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((953766636831773310150346251359927025601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (1118941853505531327376908751359927025601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082E2U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (1118941853505531327376908751359927025601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082E2LogArgument = N3.frac (1118941853505531327376908751359927025601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1118941853505531327376908751359927025601 : Int) * 6166672853910678022690587926040025000000 = (1118941853505531327376908751359927025601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082E2U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082E2AtanArgument_exact : q11EdgeS002G013082E2U / q11EdgeS002G013082Y = q11EdgeS002G013082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G013082E2U = N3.frac (30883112486143188449) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30883112486143188449 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (30883112486143188449 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082E2U / q11EdgeS002G013082Y) = N3.frac (30883112486143188449) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082E2AtanArgument = N3.frac (30883112486143188449) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30883112486143188449 : Int) * 12852051068750000000 = (30883112486143188449 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082E2U / q11EdgeS002G013082Y) = q11EdgeS002G013082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082E2LogK : Int := -2
def q11EdgeS002G013082E2LogDown : Rat := ((199506218001 : Rat) / 274877906944)
def q11EdgeS002G013082E2LogUp : Rat := ((798024872005 : Rat) / 1099511627776)
def q11EdgeS002G013082E2LogY : Rat := ((-75371688943 : Rat) / 474384124945)
theorem q11EdgeS002G013082E2LogK_exact : logRed q11EdgeS002G013082E2LogArgument = q11EdgeS002G013082E2LogK := by
  have hBridge1 : q11EdgeS002G013082E2LogArgument = N3.frac (1118941853505531327376908751359927025601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (734265280987337855749543445527937334401 : Int) * 1118941853505531327376908751359927025601 + (-133232323805162271803814676631735231697 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082E2LogArgument.num = (1118941853505531327376908751359927025601 : Int) ∧ q11EdgeS002G013082E2LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (734265280987337855749543445527937334401) (-133232323805162271803814676631735231697) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1118941853505531327376908751359927025601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1118941853505531327376908751359927025601 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1118941853505531327376908751359927025601 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (770834106738834752836323490755003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1118941853505531327376908751359927025601 : Int) * 8 * (770834106738834752836323490755003125000 : Int) = (1118941853505531327376908751359927025601 : Int) * 6166672853910678022690587926040025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G013082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1118941853505531327376908751359927025601) (770834106738834752836323490755003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (770834106738834752836323490755003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770834106738834752836323490755003124999 rfl
  have hInt42 : (4 : Int) * 770834106738834752836323490755003125000 < (1118941853505531327376908751359927025601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273489133561254970785432291059768576802 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G013082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1118941853505531327376908751359927025601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G013082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G013082E2LogDown_exact : rdn (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK) = q11EdgeS002G013082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G013082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G013082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G013082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G013082E2LogArgument = N3.frac (1118941853505531327376908751359927025601) (6166672853910678022690587926040025000000) := rfl
  have hInt11 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1118941853505531327376908751359927025601 : Int) * 4 * (1541668213477669505672646981510006250000 : Int) = (1118941853505531327376908751359927025601 : Int) * 6166672853910678022690587926040025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK) = N3.frac (1118941853505531327376908751359927025601) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1541668213477669505672646981510006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (798024872004 : Int) * 1541668213477669505672646981510006250000 ≤ (1118941853505531327376908751359927025601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408726607318834139373325273639509693376 rfl
  have hInt19 : (1118941853505531327376908751359927025601 : Int) * 1099511627776 < ((798024872004 : Int)+1) * 1541668213477669505672646981510006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132941606158835366299321707870496556623 rfl
  have hBridge20 : (rdn (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK)) = N3.frac (798024872004) 1099511627776 := root129_rdn_cert (798024872004 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G013082E2LogDown = N3.frac (199506218001) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (798024872004 : Int) * 274877906944 = (199506218001 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK)) = q11EdgeS002G013082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G013082E2LogUp_exact : rup (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK) = q11EdgeS002G013082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G013082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G013082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G013082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G013082E2LogArgument = N3.frac (1118941853505531327376908751359927025601) (6166672853910678022690587926040025000000) := rfl
  have hInt18 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1118941853505531327376908751359927025601 : Int) * 4 * (1541668213477669505672646981510006250000 : Int) = (1118941853505531327376908751359927025601 : Int) * 6166672853910678022690587926040025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK) = N3.frac (1118941853505531327376908751359927025601) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1541668213477669505672646981510006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((798024872005 : Int)-1) * 1541668213477669505672646981510006250000 < (1118941853505531327376908751359927025601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408726607318834139373325273639509693375 rfl
  have hInt26 : (1118941853505531327376908751359927025601 : Int) * 1099511627776 ≤ (798024872005 : Int) * 1541668213477669505672646981510006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132941606158835366299321707870496556624 rfl
  have hBridge27 : (rup (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK)) = N3.frac (798024872005) 1099511627776 := root129_rup_cert (798024872005 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G013082E2LogUp = N3.frac (798024872005) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798024872005 : Int) * 1099511627776 = (798024872005 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G013082E2LogArgument / pow2z q11EdgeS002G013082E2LogK)) = q11EdgeS002G013082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G013082E2LogY_exact : logCoordinate q11EdgeS002G013082E2LogDown = q11EdgeS002G013082E2LogY := by
  have hBridge1 : q11EdgeS002G013082E2LogDown = N3.frac (199506218001) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((199506218001 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-75371688943 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082E2LogDown - (1 : Rat)) = N3.frac (-75371688943) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((199506218001 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (474384124945 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082E2LogDown + (1 : Rat)) = N3.frac (474384124945) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-75371688943 : Int) * 274877906944 * (474384124945 : Int) = (-75371688943 : Int) * 274877906944 * (474384124945 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082E2LogDown - (1 : Rat)) / (q11EdgeS002G013082E2LogDown + (1 : Rat))) = N3.frac (-75371688943) (474384124945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082E2LogDown = ((q11EdgeS002G013082E2LogDown - (1 : Rat)) / (q11EdgeS002G013082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082E2LogDown = N3.frac (-75371688943) (474384124945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt23 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-75371688943 : Int) * 474384124945 = (-75371688943 : Int) * 474384124945 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082E2LogDown = q11EdgeS002G013082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082E2LogH0 : Rat := ((403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612 : Rat) / 399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125)
def q11EdgeS002G013082E2LogH1 : Rat := ((601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263 : Rat) / 1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125)
def q11EdgeS002G013082E2LogH2 : Rat := ((1608641934437383659450436502368015607431108363353553968176933493384838112 : Rat) / 7897945223974853107505159527720298809554761180637728816913812450652703125)
def q11EdgeS002G013082E2LogH3 : Rat := ((5114142678571209261665099371765277806212205209263 : Rat) / 35095693056630688690535795091651247691790153883125)
def q11EdgeS002G013082E2LogH4 : Rat := ((2526571301445250219898516 : Rat) / 22278989501983503754049475)
def q11EdgeS002G013082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082E2LogP1 : Rat := ((5680891494120348457249 : Rat) / 225040297999833371253025)
def q11EdgeS002G013082E2LogP2 : Rat := ((32272528167968925090218217231174214380648001 : Rat) / 50643135723853807634250786568039318458571650625)
def q11EdgeS002G013082E2LogP3 : Rat := ((183336730763174018777883809344802436691682672178464070961265809249 : Rat) / 11396746354942067976197921396421787603975124358784601467408098774390625)
def q11EdgeS002G013082E2LogP4 : Rat := ((1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001 : Rat) / 2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625)
def q11EdgeS002G013082E2LogP5 : Rat := ((5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249 : Rat) / 577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625)
def q11EdgeS002G013082E2LogP6 : Rat := ((33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001 : Rat) / 129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625)
theorem q11EdgeS002G013082E2LogH6_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 6 0 = q11EdgeS002G013082E2LogH6 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082E2LogH5_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 5 1 = q11EdgeS002G013082E2LogH5 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5680891494120348457249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 225040297999833371253025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH6)) = q11EdgeS002G013082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 5 0 q11EdgeS002G013082E2LogH6 q11EdgeS002G013082E2LogH5 q11EdgeS002G013082E2LogH6_exact hBridge32
theorem q11EdgeS002G013082E2LogH4_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 4 2 = q11EdgeS002G013082E2LogH4 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH4 = N3.frac (2526571301445250219898516) (22278989501983503754049475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2475443277998167083783275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5680891494120348457249 : Int) * (1 : Int) * (2475443277998167083783275 : Int) = (5680891494120348457249 : Int) * 225040297999833371253025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH5) = N3.frac (5680891494120348457249) (2475443277998167083783275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2475443277998167083783275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22278989501983503754049475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2475443277998167083783275 + (5680891494120348457249 : Int) * 9) * (22278989501983503754049475 : Int) = (2526571301445250219898516 : Int) * 9 * 2475443277998167083783275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH5)) = N3.frac (2526571301445250219898516) (22278989501983503754049475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22278989501983503754049475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22278989501983503754049475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2526571301445250219898516 : Int) * 22278989501983503754049475 = (2526571301445250219898516 : Int) * 22278989501983503754049475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH5)) = q11EdgeS002G013082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 4 1 q11EdgeS002G013082E2LogH5 q11EdgeS002G013082E2LogH4 q11EdgeS002G013082E2LogH5_exact hBridge32
theorem q11EdgeS002G013082E2LogH3_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 3 3 = q11EdgeS002G013082E2LogH3 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH3 = N3.frac (5114142678571209261665099371765277806212205209263) (35095693056630688690535795091651247691790153883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E2LogH4 = N3.frac (2526571301445250219898516) (22278989501983503754049475) := rfl
  have hInt19 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22278989501983503754049475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5013670436661526955790827870235892527398593411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5680891494120348457249 : Int) * (2526571301445250219898516 : Int) * (5013670436661526955790827870235892527398593411875 : Int) = (14353177415668900839181643075626468401944542484 : Int) * 225040297999833371253025 * 22278989501983503754049475 := rfl
  have hBridge23 : ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH4) = N3.frac (14353177415668900839181643075626468401944542484) (5013670436661526955790827870235892527398593411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5013670436661526955790827870235892527398593411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35095693056630688690535795091651247691790153883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5013670436661526955790827870235892527398593411875 + (14353177415668900839181643075626468401944542484 : Int) * 7) * (35095693056630688690535795091651247691790153883125 : Int) = (5114142678571209261665099371765277806212205209263 : Int) * 7 * 5013670436661526955790827870235892527398593411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH4)) = N3.frac (5114142678571209261665099371765277806212205209263) (35095693056630688690535795091651247691790153883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35095693056630688690535795091651247691790153883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35095693056630688690535795091651247691790153883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5114142678571209261665099371765277806212205209263 : Int) * 35095693056630688690535795091651247691790153883125 = (5114142678571209261665099371765277806212205209263 : Int) * 35095693056630688690535795091651247691790153883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH4)) = q11EdgeS002G013082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 3 2 q11EdgeS002G013082E2LogH4 q11EdgeS002G013082E2LogH3 q11EdgeS002G013082E2LogH4_exact hBridge32
theorem q11EdgeS002G013082E2LogH2_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 2 4 = q11EdgeS002G013082E2LogH2 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH2 = N3.frac (1608641934437383659450436502368015607431108363353553968176933493384838112) (7897945223974853107505159527720298809554761180637728816913812450652703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E2LogH3 = N3.frac (5114142678571209261665099371765277806212205209263) (35095693056630688690535795091651247691790153883125) := rfl
  have hInt19 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35095693056630688690535795091651247691790153883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5680891494120348457249 : Int) * (5114142678571209261665099371765277806212205209263 : Int) * (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) = (29052889642413037949404596823955845520156127226008204794171003254297487 : Int) * 225040297999833371253025 * 35095693056630688690535795091651247691790153883125 := rfl
  have hBridge23 : ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH3) = N3.frac (29052889642413037949404596823955845520156127226008204794171003254297487) (7897945223974853107505159527720298809554761180637728816913812450652703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7897945223974853107505159527720298809554761180637728816913812450652703125 + (29052889642413037949404596823955845520156127226008204794171003254297487 : Int) * 5) * (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) = (1608641934437383659450436502368015607431108363353553968176933493384838112 : Int) * 5 * 7897945223974853107505159527720298809554761180637728816913812450652703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH3)) = N3.frac (1608641934437383659450436502368015607431108363353553968176933493384838112) (7897945223974853107505159527720298809554761180637728816913812450652703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1608641934437383659450436502368015607431108363353553968176933493384838112 : Int) * 7897945223974853107505159527720298809554761180637728816913812450652703125 = (1608641934437383659450436502368015607431108363353553968176933493384838112 : Int) * 7897945223974853107505159527720298809554761180637728816913812450652703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH3)) = q11EdgeS002G013082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 2 3 q11EdgeS002G013082E2LogH3 q11EdgeS002G013082E2LogH2 q11EdgeS002G013082E2LogH3_exact hBridge32
theorem q11EdgeS002G013082E2LogH1_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 1 5 = q11EdgeS002G013082E2LogH1 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH1 = N3.frac (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263) (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E2LogH2 = N3.frac (1608641934437383659450436502368015607431108363353553968176933493384838112) (7897945223974853107505159527720298809554761180637728816913812450652703125) := rfl
  have hInt19 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7897945223974853107505159527720298809554761180637728816913812450652703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5680891494120348457249 : Int) * (1608641934437383659450436502368015607431108363353553968176933493384838112 : Int) * (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) = (9138520282430636081662163569096352754154252905963353564066029717584988086024360741826817873888 : Int) * 225040297999833371253025 * 7897945223974853107505159527720298809554761180637728816913812450652703125 := rfl
  have hBridge23 : ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH2) = N3.frac (9138520282430636081662163569096352754154252905963353564066029717584988086024360741826817873888) (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 + (9138520282430636081662163569096352754154252905963353564066029717584988086024360741826817873888 : Int) * 3) * (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) = (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263 : Int) * 3 * 1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH2)) = N3.frac (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263) (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263 : Int) * 1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 = (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263 : Int) * 1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH2)) = q11EdgeS002G013082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 1 4 q11EdgeS002G013082E2LogH2 q11EdgeS002G013082E2LogH1 q11EdgeS002G013082E2LogH2_exact hBridge32
theorem q11EdgeS002G013082E2LogH0_exact : hsum (q11EdgeS002G013082E2LogY ^ 2) 0 6 = q11EdgeS002G013082E2LogH0 := by
  have hBridge1 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt2 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge6 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge8 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E2LogH0 = N3.frac (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612) (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E2LogH1 = N3.frac (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263) (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125) := rfl
  have hInt19 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5680891494120348457249 : Int) * (601590502545651190449275170620263697771086648652842563226831615659859124086127306094288345608263 : Int) * (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) = (3417570368855175683391281083206705294679182887913210154480136224635202819446133291312618902840773530939436976556648487 : Int) * 225040297999833371253025 * 1777355946789661663102839021153502035050797187240637628988296757826822408000308836057384583203125 := rfl
  have hBridge23 : ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH1) = N3.frac (3417570368855175683391281083206705294679182887913210154480136224635202819446133291312618902840773530939436976556648487) (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 + (3417570368855175683391281083206705294679182887913210154480136224635202819446133291312618902840773530939436976556648487 : Int) * 1) * (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) = (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612 : Int) * 1 * 399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH1)) = N3.frac (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612) (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612 : Int) * 399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 = (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612 : Int) * 399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082E2LogY ^ 2) * q11EdgeS002G013082E2LogH1)) = q11EdgeS002G013082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 0 5 q11EdgeS002G013082E2LogH1 q11EdgeS002G013082E2LogH0 q11EdgeS002G013082E2LogH1_exact hBridge32
theorem q11EdgeS002G013082E2LogP0_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082E2LogP0 := by
  have hBridge1 : q11EdgeS002G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082E2LogP1_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082E2LogP1 := by
  have hBridge1 : q11EdgeS002G013082E2LogP1 = N3.frac (5680891494120348457249) (225040297999833371253025) := rfl
  have hBridge2 : q11EdgeS002G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt4 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge8 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge10 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5680891494120348457249 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 1 * 225040297999833371253025 := rfl
  have hBridge15 : (q11EdgeS002G013082E2LogP0 * (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5680891494120348457249 : Int) * 225040297999833371253025 = (5680891494120348457249 : Int) * 225040297999833371253025 := rfl
  have hBridge19 : (q11EdgeS002G013082E2LogP0 * (q11EdgeS002G013082E2LogY ^ 2)) = q11EdgeS002G013082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 0 q11EdgeS002G013082E2LogP0 q11EdgeS002G013082E2LogP1 q11EdgeS002G013082E2LogP0_exact hBridge19
theorem q11EdgeS002G013082E2LogP2_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082E2LogP2 := by
  have hBridge1 : q11EdgeS002G013082E2LogP2 = N3.frac (32272528167968925090218217231174214380648001) (50643135723853807634250786568039318458571650625) := rfl
  have hBridge2 : q11EdgeS002G013082E2LogP1 = N3.frac (5680891494120348457249) (225040297999833371253025) := rfl
  have hBridge3 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt4 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge8 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge10 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge9.trans hBridge8
  have hInt11 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50643135723853807634250786568039318458571650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5680891494120348457249 : Int) * (5680891494120348457249 : Int) * (50643135723853807634250786568039318458571650625 : Int) = (32272528167968925090218217231174214380648001 : Int) * 225040297999833371253025 * 225040297999833371253025 := rfl
  have hBridge15 : (q11EdgeS002G013082E2LogP1 * (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (32272528167968925090218217231174214380648001) (50643135723853807634250786568039318458571650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50643135723853807634250786568039318458571650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50643135723853807634250786568039318458571650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32272528167968925090218217231174214380648001 : Int) * 50643135723853807634250786568039318458571650625 = (32272528167968925090218217231174214380648001 : Int) * 50643135723853807634250786568039318458571650625 := rfl
  have hBridge19 : (q11EdgeS002G013082E2LogP1 * (q11EdgeS002G013082E2LogY ^ 2)) = q11EdgeS002G013082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 1 q11EdgeS002G013082E2LogP1 q11EdgeS002G013082E2LogP2 q11EdgeS002G013082E2LogP1_exact hBridge19
theorem q11EdgeS002G013082E2LogP3_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082E2LogP3 := by
  have hBridge1 : q11EdgeS002G013082E2LogP3 = N3.frac (183336730763174018777883809344802436691682672178464070961265809249) (11396746354942067976197921396421787603975124358784601467408098774390625) := rfl
  have hBridge2 : q11EdgeS002G013082E2LogP2 = N3.frac (32272528167968925090218217231174214380648001) (50643135723853807634250786568039318458571650625) := rfl
  have hBridge3 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt4 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge8 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge10 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge9.trans hBridge8
  have hInt11 : (50643135723853807634250786568039318458571650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11396746354942067976197921396421787603975124358784601467408098774390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32272528167968925090218217231174214380648001 : Int) * (5680891494120348457249 : Int) * (11396746354942067976197921396421787603975124358784601467408098774390625 : Int) = (183336730763174018777883809344802436691682672178464070961265809249 : Int) * 50643135723853807634250786568039318458571650625 * 225040297999833371253025 := rfl
  have hBridge15 : (q11EdgeS002G013082E2LogP2 * (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (183336730763174018777883809344802436691682672178464070961265809249) (11396746354942067976197921396421787603975124358784601467408098774390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11396746354942067976197921396421787603975124358784601467408098774390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11396746354942067976197921396421787603975124358784601467408098774390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183336730763174018777883809344802436691682672178464070961265809249 : Int) * 11396746354942067976197921396421787603975124358784601467408098774390625 = (183336730763174018777883809344802436691682672178464070961265809249 : Int) * 11396746354942067976197921396421787603975124358784601467408098774390625 := rfl
  have hBridge19 : (q11EdgeS002G013082E2LogP2 * (q11EdgeS002G013082E2LogY ^ 2)) = q11EdgeS002G013082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 2 q11EdgeS002G013082E2LogP2 q11EdgeS002G013082E2LogP3 q11EdgeS002G013082E2LogP2_exact hBridge19
theorem q11EdgeS002G013082E2LogP4_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082E2LogP4 := by
  have hBridge1 : q11EdgeS002G013082E2LogP4 = N3.frac (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001) (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625) := rfl
  have hBridge2 : q11EdgeS002G013082E2LogP3 = N3.frac (183336730763174018777883809344802436691682672178464070961265809249) (11396746354942067976197921396421787603975124358784601467408098774390625) := rfl
  have hBridge3 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt4 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge8 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge10 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge9.trans hBridge8
  have hInt11 : (11396746354942067976197921396421787603975124358784601467408098774390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183336730763174018777883809344802436691682672178464070961265809249 : Int) * (5680891494120348457249 : Int) * (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 : Int) = (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001 : Int) * 11396746354942067976197921396421787603975124358784601467408098774390625 * 225040297999833371253025 := rfl
  have hBridge15 : (q11EdgeS002G013082E2LogP3 * (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001) (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001 : Int) * 2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 = (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001 : Int) * 2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 := rfl
  have hBridge19 : (q11EdgeS002G013082E2LogP3 * (q11EdgeS002G013082E2LogY ^ 2)) = q11EdgeS002G013082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 3 q11EdgeS002G013082E2LogP3 q11EdgeS002G013082E2LogP4 q11EdgeS002G013082E2LogP3_exact hBridge19
theorem q11EdgeS002G013082E2LogP5_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082E2LogP5 := by
  have hBridge1 : q11EdgeS002G013082E2LogP5 = N3.frac (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249) (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625) := rfl
  have hBridge2 : q11EdgeS002G013082E2LogP4 = N3.frac (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001) (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625) := rfl
  have hBridge3 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt4 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge8 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge10 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge9.trans hBridge8
  have hInt11 : (2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1041516074352347704421499679369643548567875815678366991775011304178235028585328665296001 : Int) * (5680891494120348457249 : Int) * (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 : Int) = (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249 : Int) * 2564727195944677724535121242645746082324382665570905669535781757325862060606506256937062890625 * 225040297999833371253025 := rfl
  have hBridge15 : (q11EdgeS002G013082E2LogP4 * (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249) (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249 : Int) * 577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 = (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249 : Int) * 577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 := rfl
  have hBridge19 : (q11EdgeS002G013082E2LogP4 * (q11EdgeS002G013082E2LogY ^ 2)) = q11EdgeS002G013082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 4 q11EdgeS002G013082E2LogP4 q11EdgeS002G013082E2LogP5 q11EdgeS002G013082E2LogP4_exact hBridge19
theorem q11EdgeS002G013082E2LogP6_exact : (q11EdgeS002G013082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082E2LogP6 := by
  have hBridge1 : q11EdgeS002G013082E2LogP6 = N3.frac (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001) (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625) := rfl
  have hBridge2 : q11EdgeS002G013082E2LogP5 = N3.frac (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249) (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625) := rfl
  have hBridge3 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hInt4 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge8 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge10 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge9.trans hBridge8
  have hInt11 : (577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5916739807777868485726863542323089459310306356808736541162938633503749716390626521288400792939484006279161249 : Int) * (5680891494120348457249 : Int) * (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 : Int) = (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001 : Int) * 577166972463667309364352628960469525331569842122599224923167357846845010481631956878060646504865486059098384775390625 * 225040297999833371253025 := rfl
  have hBridge15 : (q11EdgeS002G013082E2LogP5 * (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001) (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001 : Int) * 129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 = (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001 : Int) * 129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 := rfl
  have hBridge19 : (q11EdgeS002G013082E2LogP5 * (q11EdgeS002G013082E2LogY ^ 2)) = q11EdgeS002G013082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2LogY ^ 2) 5 q11EdgeS002G013082E2LogP5 q11EdgeS002G013082E2LogP6 q11EdgeS002G013082E2LogP5_exact hBridge19
def q11EdgeS002G013082E2LogPositive : QI := ⟨((-1876620037955 : Rat) / 1099511627776), ((-1876620037767 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082E2LogPositive_exact : logPos q11EdgeS002G013082E2LogArgument q11EdgeS002G013082E2LogK = q11EdgeS002G013082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082E2LogArgument q11EdgeS002G013082E2LogK q11EdgeS002G013082E2LogDown q11EdgeS002G013082E2LogUp q11EdgeS002G013082E2LogY q11EdgeS002G013082E2LogH0 q11EdgeS002G013082E2LogP6 q11EdgeS002G013082E2LogPositive
    q11EdgeS002G013082E2LogDown_exact q11EdgeS002G013082E2LogUp_exact q11EdgeS002G013082E2LogY_exact q11EdgeS002G013082E2LogH0_exact q11EdgeS002G013082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E2LogDown = N3.frac (199506218001) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082E2LogUp = N3.frac (798024872005) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082E2LogY = N3.frac (-75371688943) (474384124945) := rfl
  have hBridge7 : q11EdgeS002G013082E2LogH0 = N3.frac (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612) (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125) := rfl
  have hBridge8 : q11EdgeS002G013082E2LogP6 = N3.frac (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001) (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (199506218001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199506218000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (474384124945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474384124944 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-75371688943 : Int) * 1 < (0 : Int) * 474384124945 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75371688942 rfl
  have hBridge16 : q11EdgeS002G013082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082E2LogY) = N3.frac (75371688943) (474384124945) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75371688943) (474384124945))
  have hInt18 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-75371688943 : Int) * (403394282286176621072887652952812086349457083478874473026235115212498795083217079407808646930712555369894617625902351612 : Int) * (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) = (-30404508365858439192264467109144688029462135692897711092676436982180226528774535508870283981727378396684361426389437185391878626116 : Int) * 474384124945 * 399976711917321445389496371869605381054777900590961262871754978987863592263770946116496028027871781838955180649345703125 := rfl
  have hBridge22 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0) = N3.frac (-30404508365858439192264467109144688029462135692897711092676436982180226528774535508870283981727378396684361426389437185391878626116) (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-30404508365858439192264467109144688029462135692897711092676436982180226528774535508870283981727378396684361426389437185391878626116 : Int) * (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) = (-60809016731716878384528934218289376058924271385795422185352873964360453057549071017740567963454756793368722852778874370783757252232 : Int) * 1 * 189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) = N3.frac (-60809016731716878384528934218289376058924271385795422185352873964360453057549071017740567963454756793368722852778874370783757252232) (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61615774611328244606429621059540891336585648723509325735079556991052858620601076340670849123827027154070663720513814161243567102270266258033531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75371688943 : Int) * (33612356846928558629826210788024791712911105522868289331187008120809287229825859087942319175954372639248984920872322891134853944001 : Int) * (61615774611328244606429621059540891336585648723509325735079556991052858620601076340670849123827027154070663720513814161243567102270266258033531494140625 : Int) = (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * 474384124945 * 129885827478885312862795130985874840438239295945269009607076022030547585951113337884108332477299878954259181971989617421752880243340087890625 := rfl
  have hBridge32 : ((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) = N3.frac (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943) (61615774611328244606429621059540891336585648723509325735079556991052858620601076340670849123827027154070663720513814161243567102270266258033531494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (474384124945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-75371688943 : Int) * (-75371688943 : Int) * (225040297999833371253025 : Int) = (5680891494120348457249 : Int) * 474384124945 * 474384124945 := rfl
  have hBridge37 : (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) = N3.frac (5680891494120348457249) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082E2LogY ^ 2) = (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogY) := pow_two q11EdgeS002G013082E2LogY
  have hBridge39 : (q11EdgeS002G013082E2LogY ^ 2) = N3.frac (5680891494120348457249) (225040297999833371253025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 225040297999833371253025 - (5680891494120348457249 : Int) * 1) * (225040297999833371253025 : Int) = (219359406505713022795776 : Int) * 1 * 225040297999833371253025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2)) = N3.frac (219359406505713022795776) (225040297999833371253025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (61615774611328244606429621059540891336585648723509325735079556991052858620601076340670849123827027154070663720513814161243567102270266258033531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (225040297999833371253025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (60060353057925438846779612569083364386683048706331228669760731533300174446581661949629107388054541239468027449781739189835457744986037865676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (219359406505713022795776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * 225040297999833371253025 * (60060353057925438846779612569083364386683048706331228669760731533300174446581661949629107388054541239468027449781739189835457744986037865676800000000000 : Int) = (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * 61615774611328244606429621059540891336585648723509325735079556991052858620601076340670849123827027154070663720513814161243567102270266258033531494140625 * (219359406505713022795776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))) = N3.frac (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943) (60060353057925438846779612569083364386683048706331228669760731533300174446581661949629107388054541239468027449781739189835457744986037865676800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (60060353057925438846779612569083364386683048706331228669760731533300174446581661949629107388054541239468027449781739189835457744986037865676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * (30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 : Int) = (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * 1 * 60060353057925438846779612569083364386683048706331228669760731533300174446581661949629107388054541239468027449781739189835457744986037865676800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2)))) = N3.frac (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943) (30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G013082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G013082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G013082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G013082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((798024872005 : Int) * 274877906944 - (199506218001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G013082E2LogUp - q11EdgeS002G013082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (798024872004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (199506218001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (798024872004 : Int) = (1 : Int) * 1099511627776 * (199506218001 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082E2LogUp - q11EdgeS002G013082E2LogDown) / q11EdgeS002G013082E2LogDown) = N3.frac (1) (798024872004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1387394155638077637360609050345825717332378425116251382271472898419234029716036391036432380664059902631711434089958175285199073909177474697134080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-60809016731716878384528934218289376058924271385795422185352873964360453057549071017740567963454756793368722852778874370783757252232 : Int) * 30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 - (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * 189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125) * (1387394155638077637360609050345825717332378425116251382271472898419234029716036391036432380664059902631711434089958175285199073909177474697134080000000000 : Int) = (-444634327465890257754740030568844622594629503375780664195353038694860309597989097694339026994898280893164389956012996922563368539522449931712887090305301 : Int) * 189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 * 30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) = N3.frac (-444634327465890257754740030568844622594629503375780664195353038694860309597989097694339026994898280893164389956012996922563368539522449931712887090305301) (1387394155638077637360609050345825717332378425116251382271472898419234029716036391036432380664059902631711434089958175285199073909177474697134080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1387394155638077637360609050345825717332378425116251382271472898419234029716036391036432380664059902631711434089958175285199073909177474697134080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-444634327465890257754740030568844622594629503375780664195353038694860309597989097694339026994898280893164389956012996922563368539522449931712887090305301 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1387394155638077637360609050345825717332378425116251382271472898419234029716036391036432380664059902631711434089958175285199073909177474697134080000000000) * (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 : Int) = (-115623585062385214218596391942256060896343212983050936786312194941349489456705142180014736237389839883652239900626707562358716972194203467529073933418911988616481 : Int) * 1387394155638077637360609050345825717332378425116251382271472898419234029716036391036432380664059902631711434089958175285199073909177474697134080000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogK : Rat) * L2.hi)) = N3.frac (-115623585062385214218596391942256060896343212983050936786312194941349489456705142180014736237389839883652239900626707562358716972194203467529073933418911988616481) (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-60809016731716878384528934218289376058924271385795422185352873964360453057549071017740567963454756793368722852778874370783757252232 : Int) * 30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 + (2533420104907815585990599441663355510357900002479878076628752685044452562511976803234138162856057059726184444584486189168474663732980112880943 : Int) * 189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125) * (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 : Int) = (-2223171636159011200306289352116566170924677271093553519831061522071817807499408404591161851880319573226323588186567771214784223301776955013927623300530839 : Int) * 189742602481276887059378841063615062334134095483167357063809603463604531991073251899388714285570149298330696285414258263748876953125 * 30030176528962719423389806284541682193341524353165614334880365766650087223290830974814553694027270619734013724890869594917728872493018932838400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) = N3.frac (-2223171636159011200306289352116566170924677271093553519831061522071817807499408404591161851880319573226323588186567771214784223301776955013927623300530839) (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (798024872004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2223171636159011200306289352116566170924677271093553519831061522071817807499408404591161851880319573226323588186567771214784223301776955013927623300530839 : Int) * 798024872004 + (1 : Int) * 6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000) * (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 : Int) = (-2223171636150318525401595883505998515111956113245467041275554907489590427957574700151918701151271632850344795696432649210104085477191363879310023300530839 : Int) * 6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 * 798024872004 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogUp - q11EdgeS002G013082E2LogDown) / q11EdgeS002G013082E2LogDown)) = N3.frac (-2223171636150318525401595883505998515111956113245467041275554907489590427957574700151918701151271632850344795696432649210104085477191363879310023300530839) (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2223171636150318525401595883505998515111956113245467041275554907489590427957574700151918701151271632850344795696432649210104085477191363879310023300530839 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000) * (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 : Int) = (-115623585050870245826155198476488430288581518704370326074646823161702286001089072675093166177620502622657694218104510937075222132728183276785847342695401825071839 : Int) * 6936970778190388186803045251729128586661892125581256911357364492096170148580181955182161903320299513158557170449790876425995369545887373485670400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogUp - q11EdgeS002G013082E2LogDown) / q11EdgeS002G013082E2LogDown)) + ((q11EdgeS002G013082E2LogK : Rat) * L2.lo)) = N3.frac (-115623585050870245826155198476488430288581518704370326074646823161702286001089072675093166177620502622657694218104510937075222132728183276785847342695401825071839) (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1876620037955 : Int) * 67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 ≤ (-115623585062385214218596391942256060896343212983050936786312194941349489456705142180014736237389839883652239900626707562358716972194203467529073933418911988616481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52731532451488494764819943096176539578912985087382136244383373705866842564069791888870714260069832517182822098431680819887023080384346132401034493411793509023744 rfl
  have hInt115 : (-115623585062385214218596391942256060896343212983050936786312194941349489456705142180014736237389839883652239900626707562358716972194203467529073933418911988616481 : Int) * 1099511627776 < ((-1876620037955 : Int)+1) * 67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15012322804277014871928545690240731775207055201497325780590888912259819043158547517205085577042467416006212769242058207710587950337210249294965506588206490976255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogK : Rat) * L2.hi))) = N3.frac (-1876620037955) 1099511627776 := root129_rdn_cert (-1876620037955 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1876620037767 : Int)-1) * 67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 < (-115623585050870245826155198476488430288581518704370326074646823161702286001089072675093166177620502622657694218104510937075222132728183276785847342695401825071839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45472240585544794595155002946887452610249908259897454826306922606857872271840262583305767648912021058406626560031811066513426900020378768062635964861092972199935 rfl
  have hInt119 : (-115623585050870245826155198476488430288581518704370326074646823161702286001089072675093166177620502622657694218104510937075222132728183276785847342695401825071839 : Int) * 1099511627776 ≤ (-1876620037767 : Int) * 67743855255765509636748488786417271354120040288879462024974262618126661607228339406075799837112299933189034867673739027597611030721556381696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22271614670220715041593485839529818743870132028982007198667340011268789335388076822770032188200278874782408307641927961084184130701177613633364035138907027800064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogUp - q11EdgeS002G013082E2LogDown) / q11EdgeS002G013082E2LogDown)) + ((q11EdgeS002G013082E2LogK : Rat) * L2.lo))) = N3.frac (-1876620037767) 1099511627776 := root129_rup_cert (-1876620037767 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082E2LogPositive.lo = N3.frac (-1876620037955) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082E2LogPositive.hi = N3.frac (-1876620037767) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1876620037955 : Int) * 1099511627776 = (-1876620037955 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogK : Rat) * L2.hi))) = q11EdgeS002G013082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1876620037767 : Int) * 1099511627776 = (-1876620037767 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082E2LogY * q11EdgeS002G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E2LogY) * q11EdgeS002G013082E2LogP6) / ((1 : Rat) - (q11EdgeS002G013082E2LogY ^ 2))))) + ((q11EdgeS002G013082E2LogUp - q11EdgeS002G013082E2LogDown) / q11EdgeS002G013082E2LogDown)) + ((q11EdgeS002G013082E2LogK : Rat) * L2.lo))) = q11EdgeS002G013082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082E2LogValue : QI := ⟨((-1876620037955 : Rat) / 1099511627776), ((-1876620037767 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082E2LogValue_exact : logI q11EdgeS002G013082E2LogArgument = q11EdgeS002G013082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082E2LogArgument q11EdgeS002G013082E2LogK q11EdgeS002G013082E2LogPositive q11EdgeS002G013082E2LogValue q11EdgeS002G013082E2LogK_exact q11EdgeS002G013082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E2LogArgument = N3.frac (1118941853505531327376908751359927025601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (1118941853505531327376908751359927025601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118941853505531327376908751359927025600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082E2LogPositive.lo = N3.frac (-1876620037955) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082E2LogPositive.hi = N3.frac (-1876620037767) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082E2LogValue.lo = N3.frac (-1876620037955) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082E2LogValue.hi = N3.frac (-1876620037767) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1876620037955 : Int) * 1099511627776 = (-1876620037955 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082E2LogPositive.lo = q11EdgeS002G013082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1876620037767 : Int) * 1099511627776 = (-1876620037767 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082E2LogPositive.hi = q11EdgeS002G013082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082E2AtanMagnitude : Rat := ((30883112486143188449 : Rat) / 12852051068750000000)
def q11EdgeS002G013082E2AtanReduced : Rat := ((12852051068750000000 : Rat) / 30883112486143188449)
def q11EdgeS002G013082E2AtanRatio : Rat := ((-5179010348643188449 : Rat) / 74618276041036376898)
def q11EdgeS002G013082E2AtanDown : Rat := ((-4769593993 : Rat) / 68719476736)
def q11EdgeS002G013082E2AtanUp : Rat := ((-76313503887 : Rat) / 1099511627776)
def q11EdgeS002G013082E2AtanIndex : Nat := 2
theorem q11EdgeS002G013082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082E2AtanArgument = q11EdgeS002G013082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082E2AtanArgument = N3.frac (30883112486143188449) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (30883112486143188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30883112486143188449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082E2AtanMagnitude = N3.frac (30883112486143188449) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30883112486143188449 : Int) * 12852051068750000000 = (30883112486143188449 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082E2AtanArgument = q11EdgeS002G013082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082E2AtanMagnitude = q11EdgeS002G013082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G013082E2AtanMagnitude = N3.frac (30883112486143188449) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (30883112486143188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18031061417393188448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (30883112486143188449 : Int) = (12852051068750000000 : Int) * 1 * (30883112486143188449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082E2AtanMagnitude) = N3.frac (12852051068750000000) (30883112486143188449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082E2AtanReduced = N3.frac (12852051068750000000) (30883112486143188449) := rfl
  have hInt14 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 30883112486143188449 = (12852051068750000000 : Int) * 30883112486143188449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082E2AtanMagnitude) = q11EdgeS002G013082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082E2AtanIndex_exact : atIdx q11EdgeS002G013082E2AtanReduced = q11EdgeS002G013082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G013082E2AtanReduced = N3.frac (12852051068750000000) (30883112486143188449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (30883112486143188449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30883112486143188448 rfl
  have hInt12 : (1 : Int) * 30883112486143188449 ≤ (12852051068750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71933296063856811551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G013082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (30883112486143188449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30883112486143188448 rfl
  have hInt24 : (3 : Int) * 30883112486143188449 ≤ (12852051068750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10167071091570434653 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G013082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30883112486143188449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30883112486143188448 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (12852051068750000000 : Int) * 8 < (5 : Int) * 30883112486143188449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51599153880715942244 rfl
  have hBridge37 : q11EdgeS002G013082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G013082E2AtanIndex]
theorem q11EdgeS002G013082E2AtanRatio_exact : (q11EdgeS002G013082E2AtanReduced - (q11EdgeS002G013082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082E2AtanReduced * ((q11EdgeS002G013082E2AtanIndex : Rat) / 4)) = q11EdgeS002G013082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G013082E2AtanReduced = N3.frac (12852051068750000000) (30883112486143188449) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G013082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G013082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G013082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61766224972286376898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 2 - (1 : Int) * 30883112486143188449) * (61766224972286376898 : Int) = (-5179010348643188449 : Int) * 30883112486143188449 * 2 := rfl
  have hBridge16 : (q11EdgeS002G013082E2AtanReduced - ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5179010348643188449) (61766224972286376898) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (1 : Int) * (30883112486143188449 : Int) = (6426025534375000000 : Int) * 30883112486143188449 * 2 := rfl
  have hBridge22 : (q11EdgeS002G013082E2AtanReduced * ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6426025534375000000) (30883112486143188449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30883112486143188449 + (6426025534375000000 : Int) * 1) * (30883112486143188449 : Int) = (37309138020518188449 : Int) * 1 * 30883112486143188449 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082E2AtanReduced * ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37309138020518188449) (30883112486143188449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61766224972286376898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30883112486143188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74618276041036376898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37309138020518188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5179010348643188449 : Int) * 30883112486143188449 * (74618276041036376898 : Int) = (-5179010348643188449 : Int) * 61766224972286376898 * (37309138020518188449 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082E2AtanReduced - ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082E2AtanReduced * ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5179010348643188449) (74618276041036376898) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082E2AtanRatio = N3.frac (-5179010348643188449) (74618276041036376898) := rfl
  have hInt35 : (74618276041036376898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74618276041036376898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5179010348643188449 : Int) * 74618276041036376898 = (-5179010348643188449 : Int) * 74618276041036376898 := rfl
  have hBridge38 : ((q11EdgeS002G013082E2AtanReduced - ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082E2AtanReduced * ((q11EdgeS002G013082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082E2AtanDown_exact : rdn q11EdgeS002G013082E2AtanRatio = q11EdgeS002G013082E2AtanDown := by
  have hBridge1 : q11EdgeS002G013082E2AtanRatio = N3.frac (-5179010348643188449) (74618276041036376898) := rfl
  have hInt2 : 0 < (74618276041036376898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76313503888 : Int) * 74618276041036376898 ≤ (-5179010348643188449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68065391380245620000 rfl
  have hInt4 : (-5179010348643188449 : Int) * 1099511627776 < ((-76313503888 : Int)+1) * 74618276041036376898 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6552884660790756897 rfl
  have hBridge5 : (rdn q11EdgeS002G013082E2AtanRatio) = N3.frac (-76313503888) 1099511627776 := root129_rdn_cert (-76313503888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76313503888 : Int) * 68719476736 = (-4769593993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082E2AtanRatio) = q11EdgeS002G013082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082E2AtanUp_exact : rup q11EdgeS002G013082E2AtanRatio = q11EdgeS002G013082E2AtanUp := by
  have hBridge1 : q11EdgeS002G013082E2AtanRatio = N3.frac (-5179010348643188449) (74618276041036376898) := rfl
  have hInt2 : 0 < (74618276041036376898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76313503887 : Int)-1) * 74618276041036376898 < (-5179010348643188449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68065391380245619999 rfl
  have hInt4 : (-5179010348643188449 : Int) * 1099511627776 ≤ (-76313503887 : Int) * 74618276041036376898 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6552884660790756898 rfl
  have hBridge5 : (rup q11EdgeS002G013082E2AtanRatio) = N3.frac (-76313503887) 1099511627776 := root129_rup_cert (-76313503887 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082E2AtanUp = N3.frac (-76313503887) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76313503887 : Int) * 1099511627776 = (-76313503887 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082E2AtanRatio) = q11EdgeS002G013082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082E2AtanH0 : Rat := ((8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G013082E2AtanH1 : Rat := ((572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G013082E2AtanH2 : Rat := ((72731231798946652847017509918818010062842962736103793094560419819893 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G013082E2AtanH3 : Rat := ((2199534326672244273665493795884249208413025439 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G013082E2AtanH4 : Rat := ((51741290069843542194215 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G013082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082E2AtanP1 : Rat := ((22749026858061684049 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G013082E2AtanP2 : Rat := ((517518222988811856338826181005901034401 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G013082E2AtanP3 : Rat := ((11773035954308836572786029136894997202829981810753141969649 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G013082E2AtanP4 : Rat := ((267825111125497592547726396758683575580809788535788927412115727369001785428801 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G013082E2AtanP5 : Rat := ((6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G013082E2AtanP6 : Rat := ((138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G013082E2AtanH6_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 6 0 = q11EdgeS002G013082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082E2AtanH5_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 5 1 = q11EdgeS002G013082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22749026858061684049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH6)) = q11EdgeS002G013082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E2AtanDown ^ 2) 5 0 q11EdgeS002G013082E2AtanH6 q11EdgeS002G013082E2AtanH5 q11EdgeS002G013082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6decd9963382255 : q11EdgeS002G013082E2AtanH4 = N3.frac (51741290069843542194215) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanH4_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 4 2 = q11EdgeS002G013082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH4 = N3.frac (51741290069843542194215) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a6decd9963382255
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22749026858061684049 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-22749026858061684049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH5) = N3.frac (-22749026858061684049) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-22749026858061684049 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51741290069843542194215 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH5)) = N3.frac (51741290069843542194215) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51741290069843542194215 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51741290069843542194215 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH5)) = q11EdgeS002G013082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E2AtanDown ^ 2) 4 1 q11EdgeS002G013082E2AtanH5 q11EdgeS002G013082E2AtanH4 q11EdgeS002G013082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4da298a24f16b28b : q11EdgeS002G013082E2AtanH3 = N3.frac (2199534326672244273665493795884249208413025439) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanH3_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 3 3 = q11EdgeS002G013082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH3 = N3.frac (2199534326672244273665493795884249208413025439) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4da298a24f16b28b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E2AtanH4 = N3.frac (51741290069843542194215) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a6decd9963382255
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22749026858061684049 : Int) * (51741290069843542194215 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1177063997469631049506044729705511525576535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH4) = N3.frac (-1177063997469631049506044729705511525576535) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1177063997469631049506044729705511525576535 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2199534326672244273665493795884249208413025439 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH4)) = N3.frac (2199534326672244273665493795884249208413025439) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2199534326672244273665493795884249208413025439 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2199534326672244273665493795884249208413025439 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH4)) = q11EdgeS002G013082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E2AtanDown ^ 2) 3 2 q11EdgeS002G013082E2AtanH4 q11EdgeS002G013082E2AtanH3 q11EdgeS002G013082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09b8df011a0df5d7 : q11EdgeS002G013082E2AtanH2 = N3.frac (72731231798946652847017509918818010062842962736103793094560419819893) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanH2_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 2 4 = q11EdgeS002G013082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH2 = N3.frac (72731231798946652847017509918818010062842962736103793094560419819893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_09b8df011a0df5d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E2AtanH3 = N3.frac (2199534326672244273665493795884249208413025439) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4da298a24f16b28b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-22749026858061684049 : Int) * (2199534326672244273665493795884249208413025439 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-50037265472695506927936653193119906830267675295348200935417522511 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH3) = N3.frac (-50037265472695506927936653193119906830267675295348200935417522511) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-50037265472695506927936653193119906830267675295348200935417522511 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72731231798946652847017509918818010062842962736103793094560419819893 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH3)) = N3.frac (72731231798946652847017509918818010062842962736103793094560419819893) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72731231798946652847017509918818010062842962736103793094560419819893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72731231798946652847017509918818010062842962736103793094560419819893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH3)) = q11EdgeS002G013082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E2AtanDown ^ 2) 2 3 q11EdgeS002G013082E2AtanH3 q11EdgeS002G013082E2AtanH2 q11EdgeS002G013082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e1dc18d0b1499ef : q11EdgeS002G013082E2AtanH1 = N3.frac (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanH1_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 1 5 = q11EdgeS002G013082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH1 = N3.frac (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7e1dc18d0b1499ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E2AtanH2 = N3.frac (72731231798946652847017509918818010062842962736103793094560419819893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_09b8df011a0df5d7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22749026858061684049 : Int) * (72731231798946652847017509918818010062842962736103793094560419819893 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-1654564745614147418592120081822073728119419183274717253776548924628832106255824850986757 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH2) = N3.frac (-1654564745614147418592120081822073728119419183274717253776548924628832106255824850986757) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-1654564745614147418592120081822073728119419183274717253776548924628832106255824850986757 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH2)) = N3.frac (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH2)) = q11EdgeS002G013082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E2AtanDown ^ 2) 1 4 q11EdgeS002G013082E2AtanH2 q11EdgeS002G013082E2AtanH1 q11EdgeS002G013082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ad468a552532254 : q11EdgeS002G013082E2AtanH0 = N3.frac (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanH0_exact : hsum (-q11EdgeS002G013082E2AtanDown ^ 2) 0 6 = q11EdgeS002G013082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge8 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (-22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E2AtanH0 = N3.frac (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6ad468a552532254
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E2AtanH1 = N3.frac (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7e1dc18d0b1499ef
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22749026858061684049 : Int) * (572753773307689424270874376527755996587907434987661896389959344386970386943220223889692923 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-13029590972032799982478324665297432353163445147305781694625641617799612053129143150585152091207728722857285227 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH1) = N3.frac (-13029590972032799982478324665297432353163445147305781694625641617799612053129143150585152091207728722857285227) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-13029590972032799982478324665297432353163445147305781694625641617799612053129143150585152091207728722857285227 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH1)) = N3.frac (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082E2AtanDown ^ 2)) * q11EdgeS002G013082E2AtanH1)) = q11EdgeS002G013082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E2AtanDown ^ 2) 0 5 q11EdgeS002G013082E2AtanH1 q11EdgeS002G013082E2AtanH0 q11EdgeS002G013082E2AtanH1_exact hBridge33
theorem q11EdgeS002G013082E2AtanP0_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_73a3a6ce4095a53a : q11EdgeS002G013082E2AtanP1 = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanP1_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP1 = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_73a3a6ce4095a53a
  have hBridge2 : q11EdgeS002G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge10 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22749026858061684049 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E2AtanP0 * (q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22749026858061684049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (22749026858061684049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E2AtanP0 * (q11EdgeS002G013082E2AtanDown ^ 2)) = q11EdgeS002G013082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2AtanDown ^ 2) 0 q11EdgeS002G013082E2AtanP0 q11EdgeS002G013082E2AtanP1 q11EdgeS002G013082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72322d4243552ef4 : q11EdgeS002G013082E2AtanP2 = N3.frac (517518222988811856338826181005901034401) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanP2_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP2 = N3.frac (517518222988811856338826181005901034401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_72322d4243552ef4
  have hBridge2 : q11EdgeS002G013082E2AtanP1 = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_73a3a6ce4095a53a
  have hBridge3 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge10 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22749026858061684049 : Int) * (22749026858061684049 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (517518222988811856338826181005901034401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E2AtanP1 * (q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (517518222988811856338826181005901034401) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517518222988811856338826181005901034401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (517518222988811856338826181005901034401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E2AtanP1 * (q11EdgeS002G013082E2AtanDown ^ 2)) = q11EdgeS002G013082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2AtanDown ^ 2) 1 q11EdgeS002G013082E2AtanP1 q11EdgeS002G013082E2AtanP2 q11EdgeS002G013082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0991a6aa163e4ef3 : q11EdgeS002G013082E2AtanP3 = N3.frac (11773035954308836572786029136894997202829981810753141969649) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanP3_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP3 = N3.frac (11773035954308836572786029136894997202829981810753141969649) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0991a6aa163e4ef3
  have hBridge2 : q11EdgeS002G013082E2AtanP2 = N3.frac (517518222988811856338826181005901034401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_72322d4243552ef4
  have hBridge3 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge10 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (517518222988811856338826181005901034401 : Int) * (22749026858061684049 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (11773035954308836572786029136894997202829981810753141969649 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E2AtanP2 * (q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (11773035954308836572786029136894997202829981810753141969649) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11773035954308836572786029136894997202829981810753141969649 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (11773035954308836572786029136894997202829981810753141969649 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E2AtanP2 * (q11EdgeS002G013082E2AtanDown ^ 2)) = q11EdgeS002G013082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2AtanDown ^ 2) 2 q11EdgeS002G013082E2AtanP2 q11EdgeS002G013082E2AtanP3 q11EdgeS002G013082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0f7ff8e6420d8735 : q11EdgeS002G013082E2AtanP4 = N3.frac (267825111125497592547726396758683575580809788535788927412115727369001785428801) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanP4_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP4 = N3.frac (267825111125497592547726396758683575580809788535788927412115727369001785428801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0f7ff8e6420d8735
  have hBridge2 : q11EdgeS002G013082E2AtanP3 = N3.frac (11773035954308836572786029136894997202829981810753141969649) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0991a6aa163e4ef3
  have hBridge3 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge10 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11773035954308836572786029136894997202829981810753141969649 : Int) * (22749026858061684049 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (267825111125497592547726396758683575580809788535788927412115727369001785428801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E2AtanP3 * (q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (267825111125497592547726396758683575580809788535788927412115727369001785428801) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267825111125497592547726396758683575580809788535788927412115727369001785428801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (267825111125497592547726396758683575580809788535788927412115727369001785428801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E2AtanP3 * (q11EdgeS002G013082E2AtanDown ^ 2)) = q11EdgeS002G013082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2AtanDown ^ 2) 3 q11EdgeS002G013082E2AtanP3 q11EdgeS002G013082E2AtanP4 q11EdgeS002G013082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_63786066dbe00246 : q11EdgeS002G013082E2AtanP5 = N3.frac (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanP5_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP5 = N3.frac (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_63786066dbe00246
  have hBridge2 : q11EdgeS002G013082E2AtanP4 = N3.frac (267825111125497592547726396758683575580809788535788927412115727369001785428801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0f7ff8e6420d8735
  have hBridge3 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge10 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267825111125497592547726396758683575580809788535788927412115727369001785428801 : Int) * (22749026858061684049 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E2AtanP4 * (q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E2AtanP4 * (q11EdgeS002G013082E2AtanDown ^ 2)) = q11EdgeS002G013082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2AtanDown ^ 2) 4 q11EdgeS002G013082E2AtanP4 q11EdgeS002G013082E2AtanP5 q11EdgeS002G013082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_319924ff619c96ad : q11EdgeS002G013082E2AtanP6 = N3.frac (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanP6_exact : (q11EdgeS002G013082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G013082E2AtanP6 = N3.frac (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_319924ff619c96ad
  have hBridge2 : q11EdgeS002G013082E2AtanP5 = N3.frac (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_63786066dbe00246
  have hBridge3 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4769593993 : Int) * (-4769593993 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22749026858061684049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E2AtanDown ^ 2) = (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanDown) := pow_two q11EdgeS002G013082E2AtanDown
  have hBridge10 : (q11EdgeS002G013082E2AtanDown ^ 2) = N3.frac (22749026858061684049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6092760646257299878760664085346952795507570907641584678372954358973773683090447142950735646895249 : Int) * (22749026858061684049 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E2AtanP5 * (q11EdgeS002G013082E2AtanDown ^ 2)) = N3.frac (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E2AtanP5 * (q11EdgeS002G013082E2AtanDown ^ 2)) = q11EdgeS002G013082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E2AtanDown ^ 2) 5 q11EdgeS002G013082E2AtanP5 q11EdgeS002G013082E2AtanP6 q11EdgeS002G013082E2AtanP5_exact hBridge19
def q11EdgeS002G013082E2AtanSeries : QI := ⟨((-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777 : Rat) / (45045 * 2 ^ 468)), ((-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G013082E2AtanShifted : QI := ⟨((1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103 : Rat) / (4295825958251953125 * 2 ^ 468)), ((258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G013082E2AtanPositive : QI := ⟨((770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931 : Rat) / (859165191650390625 * 2 ^ 468)), ((3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS002G013082E2AtanValue : QI := ⟨((161689275529 : Rat) / 137438953472), ((646757102117 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c8b876eaf5cca8ff : q11EdgeS002G013082E2AtanSeries.lo = N3.frac (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5d3ebe367707b5d : q11EdgeS002G013082E2AtanSeries.hi = N3.frac (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanSeries_exact : atser q11EdgeS002G013082E2AtanRatio = q11EdgeS002G013082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082E2AtanRatio q11EdgeS002G013082E2AtanDown q11EdgeS002G013082E2AtanUp q11EdgeS002G013082E2AtanH0 q11EdgeS002G013082E2AtanP6 q11EdgeS002G013082E2AtanSeries
    q11EdgeS002G013082E2AtanDown_exact q11EdgeS002G013082E2AtanUp_exact q11EdgeS002G013082E2AtanH0_exact q11EdgeS002G013082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E2AtanDown = N3.frac (-4769593993) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G013082E2AtanUp = N3.frac (-76313503887) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082E2AtanH0 = N3.frac (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6ad468a552532254
  have hBridge7 : q11EdgeS002G013082E2AtanP6 = N3.frac (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_319924ff619c96ad
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4769593993 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4769593992 rfl
  have hBridge11 : q11EdgeS002G013082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4769593993 : Int) * (8124670458339299334654571943209755367503576586820022570306137574741304659968989113451131877312015827282797406613 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-38751379413199678862397343070319586339844566294512222623456573947517715235170998041798914101078203676528956022817343275709 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanH0) = N3.frac (-38751379413199678862397343070319586339844566294512222623456573947517715235170998041798914101078203676528956022817343275709) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G013082E2AtanDown) = N3.frac (4769593993) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4769593993) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4769593993 : Int) * (138604375581448578266735497983803000256172993938516623269725568436840957391191864343798312215075706995826775237183201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) = N3.frac (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) / (13 : Rat)) = N3.frac (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-38751379413199678862397343070319586339844566294512222623456573947517715235170998041798914101078203676528956022817343275709 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanH0) - (((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) / (13 : Rat))) = N3.frac (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-38751379413199678862397343070319586339844566294512222623456573947517715235170998041798914101078203676528956022817343275709 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (661086597176793021139411982903410401317220173057974297677927089974867030269397667284651316744563616127523463239830145730111593 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-2378976798976163974363767649963205588921769890578238278714436736720093291749878636877432314024261741537718864750607435006583408687865290525166287 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanH0) + (((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) / (13 : Rat))) = N3.frac (-2378976798976163974363767649963205588921769890578238278714436736720093291749878636877432314024261741537718864750607435006583408687865290525166287) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-76313503887 : Int) * 68719476736 - (-4769593993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS002G013082E2AtanUp - q11EdgeS002G013082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2378976798976163974363767649963205588921769890578238278714436736720093291749878636877432314024261741537718864750607435006583408687865290525166287 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanH0) + (((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G013082E2AtanUp - q11EdgeS002G013082E2AtanDown)) = N3.frac (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G013082E2AtanSeries.lo = N3.frac (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8b876eaf5cca8ff
  have hBridge53 : q11EdgeS002G013082E2AtanSeries.hi = N3.frac (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d5d3ebe367707b5d
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanH0) - (((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) / (13 : Rat))) = q11EdgeS002G013082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G013082E2AtanDown * q11EdgeS002G013082E2AtanH0) + (((-q11EdgeS002G013082E2AtanDown) * q11EdgeS002G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G013082E2AtanUp - q11EdgeS002G013082E2AtanDown)) = q11EdgeS002G013082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8f2e2f3bfc2fea8c : q11EdgeS002G013082E2AtanShifted.lo = N3.frac (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66dd6cc2c6b7153f : q11EdgeS002G013082E2AtanShifted.hi = N3.frac (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanShifted_exact : atanS q11EdgeS002G013082E2AtanReduced = q11EdgeS002G013082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082E2AtanReduced q11EdgeS002G013082E2AtanRatio q11EdgeS002G013082E2AtanIndex q11EdgeS002G013082E2AtanSeries q11EdgeS002G013082E2AtanShifted
    q11EdgeS002G013082E2AtanIndex_exact q11EdgeS002G013082E2AtanRatio_exact q11EdgeS002G013082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G013082E2AtanSeries.lo = N3.frac (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8b876eaf5cca8ff
  have hBridge9 : q11EdgeS002G013082E2AtanSeries.hi = N3.frac (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d5d3ebe367707b5d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-2378976798976168555693886085138842085046811411212319407050236028481976199784612162705952080950096024171343904576467198744183660710775200198505777 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G013082E2AtanSeries.lo) = N3.frac (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-2378976798944940247770849623625778172190588589222914701699360822312954728572682232674906212476802829756978622926758188232144302714606255290370767 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G013082E2AtanSeries.hi) = N3.frac (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G013082E2AtanShifted.lo = N3.frac (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f2e2f3bfc2fea8c
  have hBridge21 : q11EdgeS002G013082E2AtanShifted.hi = N3.frac (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66dd6cc2c6b7153f
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G013082E2AtanSeries.lo) = q11EdgeS002G013082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G013082E2AtanSeries.hi) = q11EdgeS002G013082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G013082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_36784d51ca7040f6 : q11EdgeS002G013082E2AtanPositive.lo = N3.frac (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85cd118bddcc4e40 : q11EdgeS002G013082E2AtanPositive.hi = N3.frac (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E2AtanPositive_exact : atanP q11EdgeS002G013082E2AtanMagnitude = q11EdgeS002G013082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082E2AtanMagnitude q11EdgeS002G013082E2AtanReduced q11EdgeS002G013082E2AtanShifted q11EdgeS002G013082E2AtanPositive
    q11EdgeS002G013082E2AtanReduced_exact q11EdgeS002G013082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E2AtanMagnitude = N3.frac (30883112486143188449) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (30883112486143188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18031061417393188448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082E2AtanShifted.lo = N3.frac (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f2e2f3bfc2fea8c
  have hBridge24 : q11EdgeS002G013082E2AtanShifted.hi = N3.frac (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66dd6cc2c6b7153f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) - (258225248867349908533554221586401589687233918296862739673737594205422043289308066038640314584503223157189799348930484980268575236660497760035270343746721836461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082E2AtanShifted.hi) = N3.frac (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1291126244333771379143394495081391875732977750321464600638104682138554833798650763616779177103608691288541150078485328133344398402467908967509647869064213683103 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082E2AtanShifted.lo) = N3.frac (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082E2AtanPositive.lo = N3.frac (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36784d51ca7040f6
  have hBridge46 : q11EdgeS002G013082E2AtanPositive.hi = N3.frac (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_85cd118bddcc4e40
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082E2AtanShifted.hi) = q11EdgeS002G013082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082E2AtanShifted.lo) = q11EdgeS002G013082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082E2AtanValue_exact : atanI q11EdgeS002G013082E2AtanArgument = q11EdgeS002G013082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082E2AtanArgument q11EdgeS002G013082E2AtanMagnitude q11EdgeS002G013082E2AtanPositive q11EdgeS002G013082E2AtanValue
    q11EdgeS002G013082E2AtanMagnitude_exact q11EdgeS002G013082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E2AtanArgument = N3.frac (30883112486143188449) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (30883112486143188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30883112486143188449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082E2AtanPositive.lo = N3.frac (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36784d51ca7040f6
  have hBridge10 : q11EdgeS002G013082E2AtanPositive.hi = N3.frac (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_85cd118bddcc4e40
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1293514204232 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 222250248993223399883993469890969057400712460898608995023995246576100960220284681822406931213320889127053471733312524020259581703253976745330630434981419155456 rfl
  have hInt13 : (770346333637361434218967991447488339077893071029673329545994614870207122603074673310773206037492591427899294735198998823921331687414588394526805979074316046931 : Int) * 1099511627776 < ((1293514204232 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 432558757724688847811892348635334227598483040944595845483599273865736974441075507302158586374708707086637483981772675680061740903964966845069369565018580844543 rfl
  have hBridge14 : (rdn q11EdgeS002G013082E2AtanPositive.lo) = N3.frac (1293514204232) 1099511627776 := root129_rdn_cert (1293514204232 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1293514204234 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1111731653846247333456711247148908693426483497916597463433170325756610356853517749695337716988032761838571481919735278277849793110222534653789020840021869985791 rfl
  have hInt17 : (3851731668189785334635586795256005574285054341774373327585536250785671116675952796141334374372904386365018458281862830792947410110784651797808766810221449323617 : Int) * 1099511627776 ≤ (1293514204234 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2162313379743313905022717845482607731569494011299426739104802276452579316453283195927489870952115219229883296655690720223756819925872183298210979159978130014208 rfl
  have hBridge18 : (rup q11EdgeS002G013082E2AtanPositive.hi) = N3.frac (1293514204234) 1099511627776 := root129_rup_cert (1293514204234 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082E2AtanValue.lo = N3.frac (161689275529) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G013082E2AtanValue.hi = N3.frac (646757102117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1293514204232 : Int) * 137438953472 = (161689275529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082E2AtanPositive.lo) = q11EdgeS002G013082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1293514204234 : Int) * 549755813888 = (646757102117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082E2AtanPositive.hi) = q11EdgeS002G013082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082E2 : EV := ⟨⟨((-294862129709 : Rat) / 549755813888), ((-589724259379 : Rat) / 1099511627776)⟩, ⟨((-1876620037955 : Rat) / 2199023255552), ((-1876620037767 : Rat) / 2199023255552)⟩, ⟨((161689275529 : Rat) / 137438953472), ((646757102117 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G013082E2AtU_exact : edge q11EdgeS002G013082E2U q11EdgeS002G013082Y = q11EdgeS002G013082E2 := by
  refine q11Edge082_exact q11EdgeS002G013082E2U q11EdgeS002G013082Y q11EdgeS002G013082E2LogArgument q11EdgeS002G013082E2AtanArgument q11EdgeS002G013082E2LogValue q11EdgeS002G013082E2AtanValue q11EdgeS002G013082E2
    q11EdgeS002G013082E2LogArgument_exact q11EdgeS002G013082E2AtanArgument_exact q11EdgeS002G013082E2LogValue_exact q11EdgeS002G013082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E2U = N3.frac (30883112486143188449) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (30883112486143188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30883112486143188449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082E2LogValue.lo = N3.frac (-1876620037955) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082E2LogValue.hi = N3.frac (-1876620037767) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1876620037955 : Int) * (2199023255552 : Int) = (-1876620037955 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) = N3.frac (-1876620037955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1876620037767 : Int) * (2199023255552 : Int) = (-1876620037767 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) = N3.frac (-1876620037767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082E2AtanValue.lo = N3.frac (161689275529) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G013082E2AtanValue.hi = N3.frac (646757102117) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1876620037955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4075643293507 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4075643293507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30883112486143188449 : Int) * (-4075643293507 : Int) * (172685263230065475420170485760000 : Int) = (-125868550286771779470276519100643 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) - (1 : Rat))) = N3.frac (-125868550286771779470276519100643) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134910361898488652672008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (161689275529 : Int) * (134910361898488652672008192 : Int) = (25975485329598720895234375 : Int) * 15705633198200801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.lo) = N3.frac (25975485329598720895234375) (134910361898488652672008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134910361898488652672008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-125868550286771779470276519100643 : Int) * 134910361898488652672008192 + (25975485329598720895234375 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-92619929064885416724376519100643 : Int) * 172685263230065475420170485760000 * 134910361898488652672008192 := rfl
  have hBridge57 : ((q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.lo)) = N3.frac (-92619929064885416724376519100643) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1876620037767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4075643293319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4075643293319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30883112486143188449 : Int) * (-4075643293319 : Int) * (172685263230065475420170485760000 : Int) = (-125868550280965754322881599672231 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) - (1 : Rat))) = N3.frac (-125868550280965754322881599672231) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (646757102117 : Int) * (539641447593954610688032768 : Int) = (103901941318555534219296875 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.hi) = N3.frac (103901941318555534219296875) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-125868550280965754322881599672231 : Int) * 539641447593954610688032768 + (103901941318555534219296875 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-92619929059027983372706599672231 : Int) * 172685263230065475420170485760000 * 539641447593954610688032768 := rfl
  have hBridge77 : ((q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.hi)) = N3.frac (-92619929059027983372706599672231) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-589724259418 : Int) * 172685263230065475420170485760000 ≤ (-92619929064885416724376519100643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122930978266801639056574389420032 rfl
  have hInt80 : (-92619929064885416724376519100643 : Int) * 1099511627776 < ((-589724259418 : Int)+1) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49754284963263836363596096339967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.lo))) = N3.frac (-589724259418) 1099511627776 := root129_rdn_cert (-589724259418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-589724259379 : Int)-1) * 172685263230065475420170485760000 < (-92619929059027983372706599672231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1207054608338131678141553311743 rfl
  have hInt84 : (-92619929059027983372706599672231 : Int) * 1099511627776 ≤ (-589724259379 : Int) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171478208621727343742028932448256 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.hi))) = N3.frac (-589724259379) 1099511627776 := root129_rup_cert (-589724259379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082E2.g.lo = N3.frac (-294862129709) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-589724259418 : Int) * 549755813888 = (-294862129709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.lo))) = q11EdgeS002G013082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082E2.g.hi = N3.frac (-589724259379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-589724259379 : Int) * 1099511627776 = (-589724259379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E2AtanValue.hi))) = q11EdgeS002G013082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082E2.l.lo = N3.frac (-1876620037955) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1876620037955 : Int) * 2199023255552 = (-1876620037955 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.lo) = q11EdgeS002G013082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082E2.l.hi = N3.frac (-1876620037767) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1876620037767 : Int) * 2199023255552 = (-1876620037767 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E2LogValue.hi) = q11EdgeS002G013082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082E2.a.lo = N3.frac (161689275529) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (161689275529 : Int) * 137438953472 = (161689275529 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G013082E2AtanValue.lo = q11EdgeS002G013082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082E2.a.hi = N3.frac (646757102117) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (646757102117 : Int) * 549755813888 = (646757102117 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G013082E2AtanValue.hi = q11EdgeS002G013082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082E2_exact : edge (q11EdgeS002G013082X - 2) q11EdgeS002G013082Y = q11EdgeS002G013082E2 := by
  rw [q11EdgeS002G013082E2U_exact]
  exact q11EdgeS002G013082E2AtU_exact

end Li2Lean.P0.Q11Data
end
