/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G019.Coordinates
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
def q11EdgeS000G019082P08U : Rat := ((361277106481795083551 : Rat) / 312569913953867245000)
def q11EdgeS000G019082P08LogArgument : Rat := ((130635721344569309267949719345915070769601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082P08AtanArgument : Rat := ((361277106481795083551 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082P08U_exact : q11EdgeS000G019082X - pinnedEdge 8 = q11EdgeS000G019082P08U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (40 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (361277106481795083551 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 8) = N3.frac (361277106481795083551) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P08U = N3.frac (361277106481795083551) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (361277106481795083551 : Int) * 312569913953867245000 = (361277106481795083551 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 8) = q11EdgeS000G019082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P08LogArgument_exact : q11EdgeS000G019082P08U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P08LogArgument := by
  have hBridge1 : q11EdgeS000G019082P08U = N3.frac (361277106481795083551) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361277106481795083551 : Int) * (361277106481795083551 : Int) * (97699951109127973476262091083890025000000 : Int) = (130521147667858303172793469345915070769601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082P08U * q11EdgeS000G019082P08U) = N3.frac (130521147667858303172793469345915070769601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08U ^ 2) = (q11EdgeS000G019082P08U * q11EdgeS000G019082P08U) := pow_two q11EdgeS000G019082P08U
  have hBridge8 : (q11EdgeS000G019082P08U ^ 2) = N3.frac (130521147667858303172793469345915070769601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt10 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2140781882500000 : Int) * (2140781882500000 : Int) * (3907998044365118939050483643355601 : Int) = (4582947068440243806250000000000 : Int) * 62513982790773449 * 62513982790773449 := rfl
  have hBridge14 : (q11EdgeS000G019082Y * q11EdgeS000G019082Y) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G019082Y ^ 2) = (q11EdgeS000G019082Y * q11EdgeS000G019082Y) := pow_two q11EdgeS000G019082Y
  have hBridge16 : (q11EdgeS000G019082Y ^ 2) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := hBridge15.trans hBridge14
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((130521147667858303172793469345915070769601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (130635721344569309267949719345915070769601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P08U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P08LogArgument = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130635721344569309267949719345915070769601 : Int) * 97699951109127973476262091083890025000000 = (130635721344569309267949719345915070769601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P08U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P08AtanArgument_exact : q11EdgeS000G019082P08U / q11EdgeS000G019082Y = q11EdgeS000G019082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P08U = N3.frac (361277106481795083551) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361277106481795083551 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (361277106481795083551 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P08U / q11EdgeS000G019082Y) = N3.frac (361277106481795083551) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P08AtanArgument = N3.frac (361277106481795083551) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (361277106481795083551 : Int) * 10703909412500000000 = (361277106481795083551 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P08U / q11EdgeS000G019082Y) = q11EdgeS000G019082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P08LogK : Int := 1
def q11EdgeS000G019082P08LogDown : Rat := ((183771195623 : Rat) / 274877906944)
def q11EdgeS000G019082P08LogUp : Rat := ((735084782493 : Rat) / 1099511627776)
def q11EdgeS000G019082P08LogY : Rat := ((-91106711321 : Rat) / 458649102567)
theorem q11EdgeS000G019082P08LogK_exact : logRed q11EdgeS000G019082P08LogArgument = q11EdgeS000G019082P08LogK := by
  have hBridge1 : q11EdgeS000G019082P08LogArgument = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11528114750474385980618706449587797609599 : Int) * 130635721344569309267949719345915070769601 + (15414373999932217410480087521124527348603 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P08LogArgument.num = (130635721344569309267949719345915070769601 : Int) ∧ q11EdgeS000G019082P08LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (-11528114750474385980618706449587797609599) (15414373999932217410480087521124527348603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130635721344569309267949719345915070769601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130635721344569309267949719345915070769601 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130635721344569309267949719345915070769601 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130635721344569309267949719345915070769601 : Int) * 1 * (97699951109127973476262091083890025000000 : Int) = (130635721344569309267949719345915070769601 : Int) * 97699951109127973476262091083890025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P08LogArgument / pow2z (0 : Int)) = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt41 : (4 : Int) * 97699951109127973476262091083890025000000 < (130635721344569309267949719345915070769601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1107359597196033898800793702185112308802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130635721344569309267949719345915070769601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G019082P08LogDown_exact : rdn (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK) = q11EdgeS000G019082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogArgument = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195399902218255946952524182167780050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130635721344569309267949719345915070769601 : Int) * 1 * (195399902218255946952524182167780050000000 : Int) = (130635721344569309267949719345915070769601 : Int) * 97699951109127973476262091083890025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK) = N3.frac (130635721344569309267949719345915070769601) (195399902218255946952524182167780050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195399902218255946952524182167780050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735084782492 : Int) * 195399902218255946952524182167780050000000 ≤ (130635721344569309267949719345915070769601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194607533673630164976654373387347968037376 rfl
  have hInt18 : (130635721344569309267949719345915070769601 : Int) * 1099511627776 < ((735084782492 : Int)+1) * 195399902218255946952524182167780050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792368544625781975869808780432081962623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK)) = N3.frac (735084782492) 1099511627776 := root129_rdn_cert (735084782492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P08LogDown = N3.frac (183771195623) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735084782492 : Int) * 274877906944 = (183771195623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK)) = q11EdgeS000G019082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P08LogUp_exact : rup (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK) = q11EdgeS000G019082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogArgument = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195399902218255946952524182167780050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130635721344569309267949719345915070769601 : Int) * 1 * (195399902218255946952524182167780050000000 : Int) = (130635721344569309267949719345915070769601 : Int) * 97699951109127973476262091083890025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK) = N3.frac (130635721344569309267949719345915070769601) (195399902218255946952524182167780050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195399902218255946952524182167780050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735084782493 : Int)-1) * 195399902218255946952524182167780050000000 < (130635721344569309267949719345915070769601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194607533673630164976654373387347968037375 rfl
  have hInt18 : (130635721344569309267949719345915070769601 : Int) * 1099511627776 ≤ (735084782493 : Int) * 195399902218255946952524182167780050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792368544625781975869808780432081962624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK)) = N3.frac (735084782493) 1099511627776 := root129_rup_cert (735084782493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P08LogUp = N3.frac (735084782493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735084782493 : Int) * 1099511627776 = (735084782493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P08LogArgument / pow2z q11EdgeS000G019082P08LogK)) = q11EdgeS000G019082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P08LogY_exact : logCoordinate q11EdgeS000G019082P08LogDown = q11EdgeS000G019082P08LogY := by
  have hBridge1 : q11EdgeS000G019082P08LogDown = N3.frac (183771195623) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183771195623 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91106711321 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P08LogDown - (1 : Rat)) = N3.frac (-91106711321) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183771195623 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458649102567 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P08LogDown + (1 : Rat)) = N3.frac (458649102567) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91106711321 : Int) * 274877906944 * (458649102567 : Int) = (-91106711321 : Int) * 274877906944 * (458649102567 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P08LogDown - (1 : Rat)) / (q11EdgeS000G019082P08LogDown + (1 : Rat))) = N3.frac (-91106711321) (458649102567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P08LogDown = ((q11EdgeS000G019082P08LogDown - (1 : Rat)) / (q11EdgeS000G019082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P08LogDown = N3.frac (-91106711321) (458649102567) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt23 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91106711321 : Int) * 458649102567 = (-91106711321 : Int) * 458649102567 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P08LogDown = q11EdgeS000G019082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P08LogH0 : Rat := ((53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196 : Rat) / 52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955)
def q11EdgeS000G019082P08LogH1 : Rat := ((85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201 : Rat) / 251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595)
def q11EdgeS000G019082P08LogH2 : Rat := ((245867336844802492249626208195324243182709529849307533162826023844222496 : Rat) / 1194600695294208662759979140874563010122429797885902632364339877703603355)
def q11EdgeS000G019082P08LogH3 : Rat := ((167393626655562343388884645680654328548380084765 : Rat) / 1135773320230345823360061492710178835535741015439)
def q11EdgeS000G019082P08LogH4 : Rat := ((88468625472970800443324 : Rat) / 771316330713553115294793)
def q11EdgeS000G019082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P08LogP1 : Rat := ((8300432847728029565041 : Rat) / 210358999285514485989489)
def q11EdgeS000G019082P08LogP2 : Rat := ((68897185459642446440036905651027787649331681 : Rat) / 44250908580403084027015382832864110475418481121)
def q11EdgeS000G019082P08LogP3 : Rat := ((571876461305226143269053147499152175223358917747073262552771363921 : Rat) / 9308576846448379190337499799022568910044907515994046485955895150937169)
def q11EdgeS000G019082P08LogP4 : Rat := ((4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761 : Rat) / 1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641)
def q11EdgeS000G019082P08LogP5 : Rat := ((39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201 : Rat) / 411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449)
def q11EdgeS000G019082P08LogP6 : Rat := ((327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241 : Rat) / 86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561)
theorem q11EdgeS000G019082P08LogH6_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 6 0 = q11EdgeS000G019082P08LogH6 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P08LogH5_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 5 1 = q11EdgeS000G019082P08LogH5 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8300432847728029565041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210358999285514485989489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH6)) = q11EdgeS000G019082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 5 0 q11EdgeS000G019082P08LogH6 q11EdgeS000G019082P08LogH5 q11EdgeS000G019082P08LogH6_exact hBridge32
theorem q11EdgeS000G019082P08LogH4_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 4 2 = q11EdgeS000G019082P08LogH4 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH4 = N3.frac (88468625472970800443324) (771316330713553115294793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2313948992140659345884379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8300432847728029565041 : Int) * (1 : Int) * (2313948992140659345884379 : Int) = (8300432847728029565041 : Int) * 210358999285514485989489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH5) = N3.frac (8300432847728029565041) (2313948992140659345884379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2313948992140659345884379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (771316330713553115294793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2313948992140659345884379 + (8300432847728029565041 : Int) * 9) * (771316330713553115294793 : Int) = (88468625472970800443324 : Int) * 9 * 2313948992140659345884379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH5)) = N3.frac (88468625472970800443324) (771316330713553115294793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (771316330713553115294793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (771316330713553115294793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88468625472970800443324 : Int) * 771316330713553115294793 = (88468625472970800443324 : Int) * 771316330713553115294793 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH5)) = q11EdgeS000G019082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 4 1 q11EdgeS000G019082P08LogH5 q11EdgeS000G019082P08LogH4 q11EdgeS000G019082P08LogH5_exact hBridge32
theorem q11EdgeS000G019082P08LogH3_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 3 3 = q11EdgeS000G019082P08LogH3 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH3 = N3.frac (167393626655562343388884645680654328548380084765) (1135773320230345823360061492710178835535741015439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P08LogH4 = N3.frac (88468625472970800443324) (771316330713553115294793) := rfl
  have hInt19 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (771316330713553115294793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162253331461477974765723070387168405076534430777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8300432847728029565041 : Int) * (88468625472970800443324 : Int) * (162253331461477974765723070387168405076534430777 : Int) = (734327884869195517594510756212274781692236284 : Int) * 210358999285514485989489 * 771316330713553115294793 := rfl
  have hBridge23 : ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH4) = N3.frac (734327884869195517594510756212274781692236284) (162253331461477974765723070387168405076534430777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162253331461477974765723070387168405076534430777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1135773320230345823360061492710178835535741015439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162253331461477974765723070387168405076534430777 + (734327884869195517594510756212274781692236284 : Int) * 7) * (1135773320230345823360061492710178835535741015439 : Int) = (167393626655562343388884645680654328548380084765 : Int) * 7 * 162253331461477974765723070387168405076534430777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH4)) = N3.frac (167393626655562343388884645680654328548380084765) (1135773320230345823360061492710178835535741015439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1135773320230345823360061492710178835535741015439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1135773320230345823360061492710178835535741015439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167393626655562343388884645680654328548380084765 : Int) * 1135773320230345823360061492710178835535741015439 = (167393626655562343388884645680654328548380084765 : Int) * 1135773320230345823360061492710178835535741015439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH4)) = q11EdgeS000G019082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 3 2 q11EdgeS000G019082P08LogH4 q11EdgeS000G019082P08LogH3 q11EdgeS000G019082P08LogH4_exact hBridge32
theorem q11EdgeS000G019082P08LogH2_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 2 4 = q11EdgeS000G019082P08LogH2 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH2 = N3.frac (245867336844802492249626208195324243182709529849307533162826023844222496) (1194600695294208662759979140874563010122429797885902632364339877703603355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P08LogH3 = N3.frac (167393626655562343388884645680654328548380084765) (1135773320230345823360061492710178835535741015439) := rfl
  have hInt19 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1135773320230345823360061492710178835535741015439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238920139058841732551995828174912602024485959577180526472867975540720671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8300432847728029565041 : Int) * (167393626655562343388884645680654328548380084765 : Int) * (238920139058841732551995828174912602024485959577180526472867975540720671 : Int) = (1389439557192151939526076004082328231644714054425401337991609660700365 : Int) * 210358999285514485989489 * 1135773320230345823360061492710178835535741015439 := rfl
  have hBridge23 : ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH3) = N3.frac (1389439557192151939526076004082328231644714054425401337991609660700365) (238920139058841732551995828174912602024485959577180526472867975540720671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238920139058841732551995828174912602024485959577180526472867975540720671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1194600695294208662759979140874563010122429797885902632364339877703603355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238920139058841732551995828174912602024485959577180526472867975540720671 + (1389439557192151939526076004082328231644714054425401337991609660700365 : Int) * 5) * (1194600695294208662759979140874563010122429797885902632364339877703603355 : Int) = (245867336844802492249626208195324243182709529849307533162826023844222496 : Int) * 5 * 238920139058841732551995828174912602024485959577180526472867975540720671 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH3)) = N3.frac (245867336844802492249626208195324243182709529849307533162826023844222496) (1194600695294208662759979140874563010122429797885902632364339877703603355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1194600695294208662759979140874563010122429797885902632364339877703603355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1194600695294208662759979140874563010122429797885902632364339877703603355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245867336844802492249626208195324243182709529849307533162826023844222496 : Int) * 1194600695294208662759979140874563010122429797885902632364339877703603355 = (245867336844802492249626208195324243182709529849307533162826023844222496 : Int) * 1194600695294208662759979140874563010122429797885902632364339877703603355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH3)) = q11EdgeS000G019082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 2 3 q11EdgeS000G019082P08LogH3 q11EdgeS000G019082P08LogH2 q11EdgeS000G019082P08LogH3_exact hBridge32
theorem q11EdgeS000G019082P08LogH1_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 1 5 = q11EdgeS000G019082P08LogH1 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH1 = N3.frac (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201) (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P08LogH2 = N3.frac (245867336844802492249626208195324243182709529849307533162826023844222496) (1194600695294208662759979140874563010122429797885902632364339877703603355) := rfl
  have hInt19 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1194600695294208662759979140874563010122429797885902632364339877703603355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8300432847728029565041 : Int) * (245867336844802492249626208195324243182709529849307533162826023844222496 : Int) * (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) = (2040805318930010638197170893730578081876454022355389736977299897306566530144390910503707362336 : Int) * 210358999285514485989489 * 1194600695294208662759979140874563010122429797885902632364339877703603355 := rfl
  have hBridge23 : ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH2) = N3.frac (2040805318930010638197170893730578081876454022355389736977299897306566530144390910503707362336) (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 + (2040805318930010638197170893730578081876454022355389736977299897306566530144390910503707362336 : Int) * 3) * (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) = (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201 : Int) * 3 * 251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH2)) = N3.frac (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201) (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201 : Int) * 251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 = (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201 : Int) * 251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH2)) = q11EdgeS000G019082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 1 4 q11EdgeS000G019082P08LogH2 q11EdgeS000G019082P08LogH1 q11EdgeS000G019082P08LogH2_exact hBridge32
theorem q11EdgeS000G019082P08LogH0_exact : hsum (q11EdgeS000G019082P08LogY ^ 2) 0 6 = q11EdgeS000G019082P08LogH0 := by
  have hBridge1 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt2 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge6 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge8 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P08LogH0 = N3.frac (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196) (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P08LogH1 = N3.frac (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201) (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595) := rfl
  have hInt19 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8300432847728029565041 : Int) * (85805807588219860063173819744290050713554289786034257393879985593801620794780137842556359074201 : Int) * (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) = (712225343831091141502554910433232600408495838522088113215480238565469656974042042384407121784966820916566167474607241 : Int) * 210358999285514485989489 * 251295006807869548274929946551678417895033507291036602970708057089485162793907240796157955135595 := rfl
  have hBridge23 : ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH1) = N3.frac (712225343831091141502554910433232600408495838522088113215480238565469656974042042384407121784966820916566167474607241) (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 + (712225343831091141502554910433232600408495838522088113215480238565469656974042042384407121784966820916566167474607241 : Int) * 1) * (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) = (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196 : Int) * 1 * 52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH1)) = N3.frac (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196) (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196 : Int) * 52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 = (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196 : Int) * 52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P08LogY ^ 2) * q11EdgeS000G019082P08LogH1)) = q11EdgeS000G019082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 0 5 q11EdgeS000G019082P08LogH1 q11EdgeS000G019082P08LogH0 q11EdgeS000G019082P08LogH1_exact hBridge32
theorem q11EdgeS000G019082P08LogP0_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P08LogP0 := by
  have hBridge1 : q11EdgeS000G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P08LogP1_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P08LogP1 := by
  have hBridge1 : q11EdgeS000G019082P08LogP1 = N3.frac (8300432847728029565041) (210358999285514485989489) := rfl
  have hBridge2 : q11EdgeS000G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt4 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge8 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge10 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8300432847728029565041 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 1 * 210358999285514485989489 := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogP0 * (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8300432847728029565041 : Int) * 210358999285514485989489 = (8300432847728029565041 : Int) * 210358999285514485989489 := rfl
  have hBridge19 : (q11EdgeS000G019082P08LogP0 * (q11EdgeS000G019082P08LogY ^ 2)) = q11EdgeS000G019082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 0 q11EdgeS000G019082P08LogP0 q11EdgeS000G019082P08LogP1 q11EdgeS000G019082P08LogP0_exact hBridge19
theorem q11EdgeS000G019082P08LogP2_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P08LogP2 := by
  have hBridge1 : q11EdgeS000G019082P08LogP2 = N3.frac (68897185459642446440036905651027787649331681) (44250908580403084027015382832864110475418481121) := rfl
  have hBridge2 : q11EdgeS000G019082P08LogP1 = N3.frac (8300432847728029565041) (210358999285514485989489) := rfl
  have hBridge3 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt4 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge8 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge10 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge9.trans hBridge8
  have hInt11 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44250908580403084027015382832864110475418481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8300432847728029565041 : Int) * (8300432847728029565041 : Int) * (44250908580403084027015382832864110475418481121 : Int) = (68897185459642446440036905651027787649331681 : Int) * 210358999285514485989489 * 210358999285514485989489 := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogP1 * (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (68897185459642446440036905651027787649331681) (44250908580403084027015382832864110475418481121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44250908580403084027015382832864110475418481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44250908580403084027015382832864110475418481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68897185459642446440036905651027787649331681 : Int) * 44250908580403084027015382832864110475418481121 = (68897185459642446440036905651027787649331681 : Int) * 44250908580403084027015382832864110475418481121 := rfl
  have hBridge19 : (q11EdgeS000G019082P08LogP1 * (q11EdgeS000G019082P08LogY ^ 2)) = q11EdgeS000G019082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 1 q11EdgeS000G019082P08LogP1 q11EdgeS000G019082P08LogP2 q11EdgeS000G019082P08LogP1_exact hBridge19
theorem q11EdgeS000G019082P08LogP3_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P08LogP3 := by
  have hBridge1 : q11EdgeS000G019082P08LogP3 = N3.frac (571876461305226143269053147499152175223358917747073262552771363921) (9308576846448379190337499799022568910044907515994046485955895150937169) := rfl
  have hBridge2 : q11EdgeS000G019082P08LogP2 = N3.frac (68897185459642446440036905651027787649331681) (44250908580403084027015382832864110475418481121) := rfl
  have hBridge3 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt4 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge8 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge10 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge9.trans hBridge8
  have hInt11 : (44250908580403084027015382832864110475418481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9308576846448379190337499799022568910044907515994046485955895150937169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68897185459642446440036905651027787649331681 : Int) * (8300432847728029565041 : Int) * (9308576846448379190337499799022568910044907515994046485955895150937169 : Int) = (571876461305226143269053147499152175223358917747073262552771363921 : Int) * 44250908580403084027015382832864110475418481121 * 210358999285514485989489 := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogP2 * (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (571876461305226143269053147499152175223358917747073262552771363921) (9308576846448379190337499799022568910044907515994046485955895150937169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9308576846448379190337499799022568910044907515994046485955895150937169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9308576846448379190337499799022568910044907515994046485955895150937169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571876461305226143269053147499152175223358917747073262552771363921 : Int) * 9308576846448379190337499799022568910044907515994046485955895150937169 = (571876461305226143269053147499152175223358917747073262552771363921 : Int) * 9308576846448379190337499799022568910044907515994046485955895150937169 := rfl
  have hBridge19 : (q11EdgeS000G019082P08LogP2 * (q11EdgeS000G019082P08LogY ^ 2)) = q11EdgeS000G019082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 2 q11EdgeS000G019082P08LogP2 q11EdgeS000G019082P08LogP3 q11EdgeS000G019082P08LogP2_exact hBridge19
theorem q11EdgeS000G019082P08LogP4_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P08LogP4 := by
  have hBridge1 : q11EdgeS000G019082P08LogP4 = N3.frac (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761) (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641) := rfl
  have hBridge2 : q11EdgeS000G019082P08LogP3 = N3.frac (571876461305226143269053147499152175223358917747073262552771363921) (9308576846448379190337499799022568910044907515994046485955895150937169) := rfl
  have hBridge3 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt4 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge8 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge10 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge9.trans hBridge8
  have hInt11 : (9308576846448379190337499799022568910044907515994046485955895150937169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (571876461305226143269053147499152175223358917747073262552771363921 : Int) * (8300432847728029565041 : Int) * (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 : Int) = (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761 : Int) * 9308576846448379190337499799022568910044907515994046485955895150937169 * 210358999285514485989489 := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogP3 * (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761) (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761 : Int) * 1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 = (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761 : Int) * 1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 := rfl
  have hBridge19 : (q11EdgeS000G019082P08LogP3 * (q11EdgeS000G019082P08LogY ^ 2)) = q11EdgeS000G019082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 3 q11EdgeS000G019082P08LogP3 q11EdgeS000G019082P08LogP4 q11EdgeS000G019082P08LogP3_exact hBridge19
theorem q11EdgeS000G019082P08LogP5_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P08LogP5 := by
  have hBridge1 : q11EdgeS000G019082P08LogP5 = N3.frac (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201) (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449) := rfl
  have hBridge2 : q11EdgeS000G019082P08LogP4 = N3.frac (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761) (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641) := rfl
  have hBridge3 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt4 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge8 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge10 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge9.trans hBridge8
  have hInt11 : (1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4746822164260366543734806760315009332685187697582309156518908742957914042471525950285761 : Int) * (8300432847728029565041 : Int) * (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 : Int) = (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201 : Int) * 1958142910191191285259194388714377282298962394475609893278244600697286982809666811398633416641 * 210358999285514485989489 := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogP4 * (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201) (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201 : Int) * 411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 = (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201 : Int) * 411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 := rfl
  have hBridge19 : (q11EdgeS000G019082P08LogP4 * (q11EdgeS000G019082P08LogY ^ 2)) = q11EdgeS000G019082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 4 q11EdgeS000G019082P08LogP4 q11EdgeS000G019082P08LogP5 q11EdgeS000G019082P08LogP4_exact hBridge19
theorem q11EdgeS000G019082P08LogP6_exact : (q11EdgeS000G019082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P08LogP6 := by
  have hBridge1 : q11EdgeS000G019082P08LogP6 = N3.frac (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241) (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561) := rfl
  have hBridge2 : q11EdgeS000G019082P08LogP5 = N3.frac (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201) (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449) := rfl
  have hBridge3 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hInt4 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge8 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge10 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge9.trans hBridge8
  have hInt11 : (411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39400678614550202795449705000826839401496005259991154272932707089160202378560829292074030679005653770485681201 : Int) * (8300432847728029565041 : Int) * (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 : Int) = (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241 : Int) * 411912983045844063881847688565811953081260386386420753842296967167355718281685223462801987503978055559067925683686449 * 210358999285514485989489 := rfl
  have hBridge15 : (q11EdgeS000G019082P08LogP5 * (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241) (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241 : Int) * 86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 = (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241 : Int) * 86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 := rfl
  have hBridge19 : (q11EdgeS000G019082P08LogP5 * (q11EdgeS000G019082P08LogY ^ 2)) = q11EdgeS000G019082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08LogY ^ 2) 5 q11EdgeS000G019082P08LogP5 q11EdgeS000G019082P08LogP6 q11EdgeS000G019082P08LogP5_exact hBridge19
def q11EdgeS000G019082P08LogPositive : QI := ⟨((159710461199 : Rat) / 549755813888), ((319420925833 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P08LogPositive_exact : logPos q11EdgeS000G019082P08LogArgument q11EdgeS000G019082P08LogK = q11EdgeS000G019082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P08LogArgument q11EdgeS000G019082P08LogK q11EdgeS000G019082P08LogDown q11EdgeS000G019082P08LogUp q11EdgeS000G019082P08LogY q11EdgeS000G019082P08LogH0 q11EdgeS000G019082P08LogP6 q11EdgeS000G019082P08LogPositive
    q11EdgeS000G019082P08LogDown_exact q11EdgeS000G019082P08LogUp_exact q11EdgeS000G019082P08LogY_exact q11EdgeS000G019082P08LogH0_exact q11EdgeS000G019082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08LogDown = N3.frac (183771195623) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G019082P08LogUp = N3.frac (735084782493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P08LogY = N3.frac (-91106711321) (458649102567) := rfl
  have hBridge7 : q11EdgeS000G019082P08LogH0 = N3.frac (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196) (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955) := rfl
  have hBridge8 : q11EdgeS000G019082P08LogP6 = N3.frac (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241) (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183771195623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183771195622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458649102567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458649102566 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91106711321 : Int) * 1 < (0 : Int) * 458649102567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91106711320 rfl
  have hBridge16 : q11EdgeS000G019082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082P08LogY) = N3.frac (91106711321) (458649102567) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91106711321) (458649102567))
  have hInt18 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91106711321 : Int) * (53574391501381079339673008276379099912503578758112751522976924358376120169790312386777328851462150617663616630214368196 : Int) * (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) = (-4880986620714561768210986067571714438886279908294766139772861746063026328649091495724532597177646645081300963813755249579375546916 : Int) * 458649102567 * 52862166157549988198170453365945867312095082919590663409761444119810650512816270344392921729677183796747050462739760955 := rfl
  have hBridge22 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0) = N3.frac (-4880986620714561768210986067571714438886279908294766139772861746063026328649091495724532597177646645081300963813755249579375546916) (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4880986620714561768210986067571714438886279908294766139772861746063026328649091495724532597177646645081300963813755249579375546916 : Int) * (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) = (-9761973241429123536421972135143428877772559816589532279545723492126052657298182991449065194355293290162601927627510499158751093832 : Int) * 1 * 24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) = N3.frac (-9761973241429123536421972135143428877772559816589532279545723492126052657298182991449065194355293290162601927627510499158751093832) (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39741762610731529925621837279513012371356730116815084540910746906650866244201474764195651997888095480491078655196457531788136563346356731420817925718087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91106711321 : Int) * (327042686994987814327933168160352850953114989434145249330625453108325828809757795387122215176773150359256923388857341375082620494241 : Int) * (39741762610731529925621837279513012371356730116815084540910746906650866244201474764195651997888095480491078655196457531788136563346356731420817925718087 : Int) = (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * 458649102567 * 86649602906234852015008799007749988648102676440737622983534184865769089471171364103186423662465588483531120017399080140187123104538985734561 := rfl
  have hBridge32 : ((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) = N3.frac (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361) (39741762610731529925621837279513012371356730116815084540910746906650866244201474764195651997888095480491078655196457531788136563346356731420817925718087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458649102567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91106711321 : Int) * (-91106711321 : Int) * (210358999285514485989489 : Int) = (8300432847728029565041 : Int) * 458649102567 * 458649102567 := rfl
  have hBridge37 : (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) = N3.frac (8300432847728029565041) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082P08LogY ^ 2) = (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogY) := pow_two q11EdgeS000G019082P08LogY
  have hBridge39 : (q11EdgeS000G019082P08LogY ^ 2) = N3.frac (8300432847728029565041) (210358999285514485989489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210358999285514485989489 - (8300432847728029565041 : Int) * 1) * (210358999285514485989489 : Int) = (202058566437786456424448 : Int) * 1 * 210358999285514485989489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2)) = N3.frac (202058566437786456424448) (210358999285514485989489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39741762610731529925621837279513012371356730116815084540910746906650866244201474764195651997888095480491078655196457531788136563346356731420817925718087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210358999285514485989489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38173615619534842582128808970178431312281024925780092281090630990315547770353361941173827311974221680289369429990028008005478765784256689843388949725184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (202058566437786456424448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * 210358999285514485989489 * (38173615619534842582128808970178431312281024925780092281090630990315547770353361941173827311974221680289369429990028008005478765784256689843388949725184 : Int) = (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * 39741762610731529925621837279513012371356730116815084540910746906650866244201474764195651997888095480491078655196457531788136563346356731420817925718087 * (202058566437786456424448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))) = N3.frac (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361) (38173615619534842582128808970178431312281024925780092281090630990315547770353361941173827311974221680289369429990028008005478765784256689843388949725184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38173615619534842582128808970178431312281024925780092281090630990315547770353361941173827311974221680289369429990028008005478765784256689843388949725184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * (19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 : Int) = (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * 1 * 38173615619534842582128808970178431312281024925780092281090630990315547770353361941173827311974221680289369429990028008005478765784256689843388949725184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2)))) = N3.frac (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361) (19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G019082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G019082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G019082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735084782493 : Int) * 274877906944 - (183771195623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G019082P08LogUp - q11EdgeS000G019082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735084782492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183771195623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (735084782492 : Int) = (1 : Int) * 1099511627776 * (183771195623 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082P08LogUp - q11EdgeS000G019082P08LogDown) / q11EdgeS000G019082P08LogDown) = N3.frac (1) (735084782492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9761973241429123536421972135143428877772559816589532279545723492126052657298182991449065194355293290162601927627510499158751093832 : Int) * 19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 - (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * 24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485) * (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) = (-2958735489622176962595874843587050847186204173666795222738338251857141530280187468214279230365821083672689507142297826816377686370463918859462540551116089 : Int) * 24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 * 19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) = N3.frac (-2958735489622176962595874843587050847186204173666795222738338251857141530280187468214279230365821083672689507142297826816377686370463918859462540551116089) (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2958735489622176962595874843587050847186204173666795222738338251857141530280187468214279230365821083672689507142297826816377686370463918859462540551116089 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920) * (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 : Int) = (203590565946703791943902369480159152761854840741586575522443039225845922575840984014838481440527467070208264939335684298623155012078834632793990185042251260430513506839 : Int) * 7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogK : Rat) * L2.lo)) = N3.frac (203590565946703791943902369480159152761854840741586575522443039225845922575840984014838481440527467070208264939335684298623155012078834632793990185042251260430513506839) (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9761973241429123536421972135143428877772559816589532279545723492126052657298182991449065194355293290162601927627510499158751093832 : Int) * 19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 + (29795783673696515773887754778166215829284787048094636371148861640715063426978668492263929099056316394084547959259238828711201487893013130002361 : Int) * 24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485) * (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) = (-2958735466679423533849557697693479667998217985117509195705468246072518066929588629440704491322595677399325883697195898186763788262838773181842430449298119 : Int) * 24245185067907940818532319787586596481794870285643707995879250533109074083671660725211869571743513718993948428639853434078856871485 * 19086807809767421291064404485089215656140512462890046140545315495157773885176680970586913655987110840144684714995014004002739382892128344921694474862592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) = N3.frac (-2958735466679423533849557697693479667998217985117509195705468246072518066929588629440704491322595677399325883697195898186763788262838773181842430449298119) (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735084782492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2958735466679423533849557697693479667998217985117509195705468246072518066929588629440704491322595677399325883697195898186763788262838773181842430449298119 : Int) * 735084782492 + (1 : Int) * 7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920) * (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) = (-2958735466669426835262153011777866888714374967646412463488757663274072458884338001755244240082583585641086915653368089304563587277724982895625507253660359 : Int) * 7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 * 735084782492 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogUp - q11EdgeS000G019082P08LogDown) / q11EdgeS000G019082P08LogDown)) = N3.frac (-2958735466669426835262153011777866888714374967646412463488757663274072458884338001755244240082583585641086915653368089304563587277724982895625507253660359) (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2958735466669426835262153011777866888714374967646412463488757663274072458884338001755244240082583585641086915653368089304563587277724982895625507253660359 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920) * (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 : Int) = (203590568135648620677448650609609418233207322750248046629658413779648578669434525439081524694333630877626950208356220262184194241282251109556579445131095503746672981481 : Int) * 7348421006760457197059795726759348027614097298212667764109946465635742945793022173675961757555037673455703615273080391541054662413469412794852372822097920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogUp - q11EdgeS000G019082P08LogDown) / q11EdgeS000G019082P08LogDown)) + ((q11EdgeS000G019082P08LogK : Rat) * L2.hi)) = N3.frac (203590568135648620677448650609609418233207322750248046629658413779648578669434525439081524694333630877626950208356220262184194241282251109556579445131095503746672981481) (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319420922398 : Int) * 700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 ≤ (203590565946703791943902369480159152761854840741586575522443039225845922575840984014838481440527467070208264939335684298623155012078834632793990185042251260430513506839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197158589982048319650775227425591708567740301614844687086632816827044374029642343480823123765112633821263540835770393253632263792326306827453236675541604444102998360064 rfl
  have hInt115 : (203590565946703791943902369480159152761854840741586575522443039225845922575840984014838481440527467070208264939335684298623155012078834632793990185042251260430513506839 : Int) * 1099511627776 < ((319420922398 : Int)+1) * 700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503641448046712323074196136286656905515940547290019410900537065531100667034908263597344005518319151138119814807795775678429376223606673976499206716458395555897001639935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogK : Rat) * L2.lo))) = N3.frac (319420922398) 1099511627776 := root129_rdn_cert (319420922398 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319420925833 : Int)-1) * 700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 < (203590568135648620677448650609609418233207322750248046629658413779648578669434525439081524694333630877626950208356220262184194241282251109556579445131095503746672981481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420119751897009343772285400005946334808833390340701693410344891096333495052811513691291839937379508197422223296493144989601255264163622115543192894619116612533413216255 rfl
  have hInt119 : (203590568135648620677448650609609418233207322750248046629658413779648578669434525439081524694333630877626950208356220262184194241282251109556579445131095503746672981481 : Int) * 1099511627776 ≤ (319420925833 : Int) * 700800038028760642724971363712248614083680848904864097987169882358145041064550607078167129283431784959383355643566168932061640015932980803952443392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280680286131751298952685963706302279274847458564162404576824991261811546011739093386875289346052276761961132347073023942460384751769358688409250497380883387466586783744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogUp - q11EdgeS000G019082P08LogDown) / q11EdgeS000G019082P08LogDown)) + ((q11EdgeS000G019082P08LogK : Rat) * L2.hi))) = N3.frac (319420925833) 1099511627776 := root129_rup_cert (319420925833 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082P08LogPositive.lo = N3.frac (159710461199) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G019082P08LogPositive.hi = N3.frac (319420925833) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319420922398 : Int) * 549755813888 = (159710461199 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogK : Rat) * L2.lo))) = q11EdgeS000G019082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319420925833 : Int) * 1099511627776 = (319420925833 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082P08LogY * q11EdgeS000G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P08LogY) * q11EdgeS000G019082P08LogP6) / ((1 : Rat) - (q11EdgeS000G019082P08LogY ^ 2))))) + ((q11EdgeS000G019082P08LogUp - q11EdgeS000G019082P08LogDown) / q11EdgeS000G019082P08LogDown)) + ((q11EdgeS000G019082P08LogK : Rat) * L2.hi))) = q11EdgeS000G019082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082P08LogValue : QI := ⟨((159710461199 : Rat) / 549755813888), ((319420925833 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P08LogValue_exact : logI q11EdgeS000G019082P08LogArgument = q11EdgeS000G019082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P08LogArgument q11EdgeS000G019082P08LogK q11EdgeS000G019082P08LogPositive q11EdgeS000G019082P08LogValue q11EdgeS000G019082P08LogK_exact q11EdgeS000G019082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08LogArgument = N3.frac (130635721344569309267949719345915070769601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (130635721344569309267949719345915070769601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130635721344569309267949719345915070769600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P08LogPositive.lo = N3.frac (159710461199) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G019082P08LogPositive.hi = N3.frac (319420925833) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082P08LogValue.lo = N3.frac (159710461199) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G019082P08LogValue.hi = N3.frac (319420925833) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159710461199 : Int) * 549755813888 = (159710461199 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G019082P08LogPositive.lo = q11EdgeS000G019082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319420925833 : Int) * 1099511627776 = (319420925833 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082P08LogPositive.hi = q11EdgeS000G019082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P08AtanMagnitude : Rat := ((361277106481795083551 : Rat) / 10703909412500000000)
def q11EdgeS000G019082P08AtanReduced : Rat := ((10703909412500000000 : Rat) / 361277106481795083551)
def q11EdgeS000G019082P08AtanRatio : Rat := ((10703909412500000000 : Rat) / 361277106481795083551)
def q11EdgeS000G019082P08AtanDown : Rat := ((32576304035 : Rat) / 1099511627776)
def q11EdgeS000G019082P08AtanUp : Rat := ((8144076009 : Rat) / 274877906944)
def q11EdgeS000G019082P08AtanIndex : Nat := 0
theorem q11EdgeS000G019082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P08AtanArgument = q11EdgeS000G019082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P08AtanArgument = N3.frac (361277106481795083551) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (361277106481795083551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361277106481795083551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P08AtanMagnitude = N3.frac (361277106481795083551) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361277106481795083551 : Int) * 10703909412500000000 = (361277106481795083551 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082P08AtanArgument = q11EdgeS000G019082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P08AtanMagnitude = q11EdgeS000G019082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P08AtanMagnitude = N3.frac (361277106481795083551) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (361277106481795083551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350573197069295083550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (361277106481795083551 : Int) = (10703909412500000000 : Int) * 1 * (361277106481795083551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P08AtanMagnitude) = N3.frac (10703909412500000000) (361277106481795083551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P08AtanReduced = N3.frac (10703909412500000000) (361277106481795083551) := rfl
  have hInt14 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 361277106481795083551 = (10703909412500000000 : Int) * 361277106481795083551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P08AtanMagnitude) = q11EdgeS000G019082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P08AtanIndex_exact : atIdx q11EdgeS000G019082P08AtanReduced = q11EdgeS000G019082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P08AtanReduced = N3.frac (10703909412500000000) (361277106481795083551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (361277106481795083551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361277106481795083550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 361277106481795083551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275645831181795083550 rfl
  have hBridge13 : q11EdgeS000G019082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P08AtanIndex]
theorem q11EdgeS000G019082P08AtanRatio_exact : (q11EdgeS000G019082P08AtanReduced - (q11EdgeS000G019082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P08AtanReduced * ((q11EdgeS000G019082P08AtanIndex : Rat) / 4)) = q11EdgeS000G019082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P08AtanReduced = N3.frac (10703909412500000000) (361277106481795083551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 361277106481795083551) * (361277106481795083551 : Int) = (10703909412500000000 : Int) * 361277106481795083551 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P08AtanReduced - ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (361277106481795083551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 361277106481795083551 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P08AtanReduced * ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P08AtanReduced * ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (361277106481795083551 : Int) = (10703909412500000000 : Int) * 361277106481795083551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P08AtanReduced - ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P08AtanReduced * ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (361277106481795083551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P08AtanRatio = N3.frac (10703909412500000000) (361277106481795083551) := rfl
  have hInt35 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (361277106481795083551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 361277106481795083551 = (10703909412500000000 : Int) * 361277106481795083551 := rfl
  have hBridge38 : ((q11EdgeS000G019082P08AtanReduced - ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P08AtanReduced * ((q11EdgeS000G019082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P08AtanDown_exact : rdn q11EdgeS000G019082P08AtanRatio = q11EdgeS000G019082P08AtanDown := by
  have hBridge1 : q11EdgeS000G019082P08AtanRatio = N3.frac (10703909412500000000) (361277106481795083551) := rfl
  have hInt2 : 0 < (361277106481795083551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32576304035 : Int) * 361277106481795083551 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68697007274396571715 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((32576304035 : Int)+1) * 361277106481795083551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292580099207398511835 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P08AtanRatio) = N3.frac (32576304035) 1099511627776 := root129_rdn_cert (32576304035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32576304035 : Int) * 1099511627776 = (32576304035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P08AtanRatio) = q11EdgeS000G019082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P08AtanUp_exact : rup q11EdgeS000G019082P08AtanRatio = q11EdgeS000G019082P08AtanUp := by
  have hBridge1 : q11EdgeS000G019082P08AtanRatio = N3.frac (10703909412500000000) (361277106481795083551) := rfl
  have hInt2 : 0 < (361277106481795083551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32576304036 : Int)-1) * 361277106481795083551 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68697007274396571714 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (32576304036 : Int) * 361277106481795083551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292580099207398511836 rfl
  have hBridge5 : (rup q11EdgeS000G019082P08AtanRatio) = N3.frac (32576304036) 1099511627776 := root129_rup_cert (32576304036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P08AtanUp = N3.frac (8144076009) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32576304036 : Int) * 274877906944 = (8144076009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P08AtanRatio) = q11EdgeS000G019082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P08AtanH0 : Rat := ((162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS000G019082P08AtanH1 : Rat := ((44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661 : Rat) / (63 * 2 ^ 320))
def q11EdgeS000G019082P08AtanH2 : Rat := ((111241619123985242997082725239110767721551012900073977708820250166894978263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G019082P08AtanH3 : Rat := ((13144540669466992703767502801865024604063691425709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G019082P08AtanH4 : Rat := ((1208057552318154009657901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G019082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P08AtanP1 : Rat := ((1061215584580757281225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P08AtanP2 : Rat := ((1126178516957078411052160240495853737500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P08AtanP3 : Rat := ((1195118193214896242600505702101183446553722622216117801738265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P08AtanP4 : Rat := ((1268278052055644546224718721373775133688034608184603873165480129293338723421875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P08AtanP5 : Rat := ((1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P08AtanP6 : Rat := ((1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P08AtanH6_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 6 0 = q11EdgeS000G019082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P08AtanH5_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 5 1 = q11EdgeS000G019082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1061215584580757281225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH6)) = q11EdgeS000G019082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P08AtanDown ^ 2) 5 0 q11EdgeS000G019082P08AtanH6 q11EdgeS000G019082P08AtanH5 q11EdgeS000G019082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b682508768abd63 : q11EdgeS000G019082P08AtanH4 = N3.frac (1208057552318154009657901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanH4_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 4 2 = q11EdgeS000G019082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH4 = N3.frac (1208057552318154009657901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b682508768abd63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1061215584580757281225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-96474144052796116475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH5) = N3.frac (-96474144052796116475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-96474144052796116475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208057552318154009657901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH5)) = N3.frac (1208057552318154009657901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208057552318154009657901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208057552318154009657901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH5)) = q11EdgeS000G019082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P08AtanDown ^ 2) 4 1 q11EdgeS000G019082P08AtanH5 q11EdgeS000G019082P08AtanH4 q11EdgeS000G019082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_41552d068622160c : q11EdgeS000G019082P08AtanH3 = N3.frac (13144540669466992703767502801865024604063691425709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanH3_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 3 3 = q11EdgeS000G019082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH3 = N3.frac (13144540669466992703767502801865024604063691425709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41552d068622160c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P08AtanH4 = N3.frac (1208057552318154009657901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b682508768abd63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1061215584580757281225 : Int) * (1208057552318154009657901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1282009501590508580808670368788938977100208725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH4) = N3.frac (-1282009501590508580808670368788938977100208725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1282009501590508580808670368788938977100208725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13144540669466992703767502801865024604063691425709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH4)) = N3.frac (13144540669466992703767502801865024604063691425709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13144540669466992703767502801865024604063691425709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13144540669466992703767502801865024604063691425709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH4)) = q11EdgeS000G019082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P08AtanDown ^ 2) 3 2 q11EdgeS000G019082P08AtanH4 q11EdgeS000G019082P08AtanH3 q11EdgeS000G019082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e4a018dd11ae5e7 : q11EdgeS000G019082P08AtanH2 = N3.frac (111241619123985242997082725239110767721551012900073977708820250166894978263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanH2_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 2 4 = q11EdgeS000G019082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH2 = N3.frac (111241619123985242997082725239110767721551012900073977708820250166894978263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e4a018dd11ae5e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P08AtanH3 = N3.frac (13144540669466992703767502801865024604063691425709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41552d068622160c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1061215584580757281225 : Int) * (13144540669466992703767502801865024604063691425709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-13949191410593953333003461538619755116094520618003330568188102908013525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH3) = N3.frac (-13949191410593953333003461538619755116094520618003330568188102908013525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-13949191410593953333003461538619755116094520618003330568188102908013525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111241619123985242997082725239110767721551012900073977708820250166894978263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH3)) = N3.frac (111241619123985242997082725239110767721551012900073977708820250166894978263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111241619123985242997082725239110767721551012900073977708820250166894978263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111241619123985242997082725239110767721551012900073977708820250166894978263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH3)) = q11EdgeS000G019082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P08AtanDown ^ 2) 2 3 q11EdgeS000G019082P08AtanH3 q11EdgeS000G019082P08AtanH2 q11EdgeS000G019082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5214ee157a75a241 : q11EdgeS000G019082P08AtanH1 = N3.frac (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanH1_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 1 5 = q11EdgeS000G019082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH1 = N3.frac (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5214ee157a75a241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P08AtanH2 = N3.frac (111241619123985242997082725239110767721551012900073977708820250166894978263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6e4a018dd11ae5e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1061215584580757281225 : Int) * (111241619123985242997082725239110767721551012900073977708820250166894978263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-23610267973673989667208738094188241424918753007826798797892105925486651002637426133625070602435 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH2) = N3.frac (-23610267973673989667208738094188241424918753007826798797892105925486651002637426133625070602435) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-23610267973673989667208738094188241424918753007826798797892105925486651002637426133625070602435 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH2)) = N3.frac (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH2)) = q11EdgeS000G019082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P08AtanDown ^ 2) 1 4 q11EdgeS000G019082P08AtanH2 q11EdgeS000G019082P08AtanH1 q11EdgeS000G019082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fad573a4abef2a1 : q11EdgeS000G019082P08AtanH0 = N3.frac (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanH0_exact : hsum (-q11EdgeS000G019082P08AtanDown ^ 2) 0 6 = q11EdgeS000G019082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge8 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (-1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P08AtanH0 = N3.frac (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fad573a4abef2a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P08AtanH1 = N3.frac (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5214ee157a75a241
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1061215584580757281225 : Int) * (44832117486365437740628247091466406165231876216481881370089981658341127590390814124348578755065661 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-47576541766286488712277818393121091139295289957431172716768516977072203968563410702202230269198008068445752478717514725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH1) = N3.frac (-47576541766286488712277818393121091139295289957431172716768516977072203968563410702202230269198008068445752478717514725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-47576541766286488712277818393121091139295289957431172716768516977072203968563410702202230269198008068445752478717514725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH1)) = N3.frac (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P08AtanDown ^ 2)) * q11EdgeS000G019082P08AtanH1)) = q11EdgeS000G019082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P08AtanDown ^ 2) 0 5 q11EdgeS000G019082P08AtanH1 q11EdgeS000G019082P08AtanH0 q11EdgeS000G019082P08AtanH1_exact hBridge33
theorem q11EdgeS000G019082P08AtanP0_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a999b26f27edf22 : q11EdgeS000G019082P08AtanP1 = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanP1_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP1 = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a999b26f27edf22
  have hBridge2 : q11EdgeS000G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge10 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1061215584580757281225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08AtanP0 * (q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1061215584580757281225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1061215584580757281225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P08AtanP0 * (q11EdgeS000G019082P08AtanDown ^ 2)) = q11EdgeS000G019082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08AtanDown ^ 2) 0 q11EdgeS000G019082P08AtanP0 q11EdgeS000G019082P08AtanP1 q11EdgeS000G019082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_baa979fbfa301b97 : q11EdgeS000G019082P08AtanP2 = N3.frac (1126178516957078411052160240495853737500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanP2_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP2 = N3.frac (1126178516957078411052160240495853737500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baa979fbfa301b97
  have hBridge2 : q11EdgeS000G019082P08AtanP1 = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a999b26f27edf22
  have hBridge3 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge10 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1061215584580757281225 : Int) * (1061215584580757281225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1126178516957078411052160240495853737500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08AtanP1 * (q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (1126178516957078411052160240495853737500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1126178516957078411052160240495853737500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1126178516957078411052160240495853737500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P08AtanP1 * (q11EdgeS000G019082P08AtanDown ^ 2)) = q11EdgeS000G019082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08AtanDown ^ 2) 1 q11EdgeS000G019082P08AtanP1 q11EdgeS000G019082P08AtanP2 q11EdgeS000G019082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6537ead0d8dadd5e : q11EdgeS000G019082P08AtanP3 = N3.frac (1195118193214896242600505702101183446553722622216117801738265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanP3_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP3 = N3.frac (1195118193214896242600505702101183446553722622216117801738265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6537ead0d8dadd5e
  have hBridge2 : q11EdgeS000G019082P08AtanP2 = N3.frac (1126178516957078411052160240495853737500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baa979fbfa301b97
  have hBridge3 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge10 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1126178516957078411052160240495853737500625 : Int) * (1061215584580757281225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1195118193214896242600505702101183446553722622216117801738265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08AtanP2 * (q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (1195118193214896242600505702101183446553722622216117801738265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1195118193214896242600505702101183446553722622216117801738265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1195118193214896242600505702101183446553722622216117801738265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P08AtanP2 * (q11EdgeS000G019082P08AtanDown ^ 2)) = q11EdgeS000G019082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08AtanDown ^ 2) 2 q11EdgeS000G019082P08AtanP2 q11EdgeS000G019082P08AtanP3 q11EdgeS000G019082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af5ad443becf6793 : q11EdgeS000G019082P08AtanP4 = N3.frac (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanP4_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP4 = N3.frac (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af5ad443becf6793
  have hBridge2 : q11EdgeS000G019082P08AtanP3 = N3.frac (1195118193214896242600505702101183446553722622216117801738265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6537ead0d8dadd5e
  have hBridge3 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge10 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1195118193214896242600505702101183446553722622216117801738265625 : Int) * (1061215584580757281225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08AtanP3 * (q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P08AtanP3 * (q11EdgeS000G019082P08AtanDown ^ 2)) = q11EdgeS000G019082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08AtanDown ^ 2) 3 q11EdgeS000G019082P08AtanP3 q11EdgeS000G019082P08AtanP4 q11EdgeS000G019082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_78f06d97aa814714 : q11EdgeS000G019082P08AtanP5 = N3.frac (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanP5_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP5 = N3.frac (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78f06d97aa814714
  have hBridge2 : q11EdgeS000G019082P08AtanP4 = N3.frac (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af5ad443becf6793
  have hBridge3 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge10 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1268278052055644546224718721373775133688034608184603873165480129293338723421875390625 : Int) * (1061215584580757281225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08AtanP4 * (q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P08AtanP4 * (q11EdgeS000G019082P08AtanDown ^ 2)) = q11EdgeS000G019082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08AtanDown ^ 2) 4 q11EdgeS000G019082P08AtanP4 q11EdgeS000G019082P08AtanP5 q11EdgeS000G019082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_85ff7b0a4ff483ca : q11EdgeS000G019082P08AtanP6 = N3.frac (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanP6_exact : (q11EdgeS000G019082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P08AtanP6 = N3.frac (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_85ff7b0a4ff483ca
  have hBridge2 : q11EdgeS000G019082P08AtanP5 = N3.frac (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78f06d97aa814714
  have hBridge3 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32576304035 : Int) * (32576304035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061215584580757281225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P08AtanDown ^ 2) = (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanDown) := pow_two q11EdgeS000G019082P08AtanDown
  have hBridge10 : (q11EdgeS000G019082P08AtanDown ^ 2) = N3.frac (1061215584580757281225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1345916434423174940967455022218870543296817664192009465432965602331614935096120848554838080550109853515625 : Int) * (1061215584580757281225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P08AtanP5 * (q11EdgeS000G019082P08AtanDown ^ 2)) = N3.frac (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P08AtanP5 * (q11EdgeS000G019082P08AtanDown ^ 2)) = q11EdgeS000G019082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P08AtanDown ^ 2) 5 q11EdgeS000G019082P08AtanP5 q11EdgeS000G019082P08AtanP6 q11EdgeS000G019082P08AtanP5_exact hBridge19
def q11EdgeS000G019082P08AtanSeries : QI := ⟨((83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Rat) / (819 * 2 ^ 520)), ((83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS000G019082P08AtanShifted : QI := ⟨((83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Rat) / (819 * 2 ^ 520)), ((83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS000G019082P08AtanPositive : QI := ⟨((413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187 : Rat) / (78105926513671875 * 2 ^ 520)), ((413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G019082P08AtanValue : QI := ⟨((105908878071 : Rat) / 68719476736), ((847271024569 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6015a590fb90c767 : q11EdgeS000G019082P08AtanSeries.lo = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da9b80f67da3ab1e : q11EdgeS000G019082P08AtanSeries.hi = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanSeries_exact : atser q11EdgeS000G019082P08AtanRatio = q11EdgeS000G019082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P08AtanRatio q11EdgeS000G019082P08AtanDown q11EdgeS000G019082P08AtanUp q11EdgeS000G019082P08AtanH0 q11EdgeS000G019082P08AtanP6 q11EdgeS000G019082P08AtanSeries
    q11EdgeS000G019082P08AtanDown_exact q11EdgeS000G019082P08AtanUp_exact q11EdgeS000G019082P08AtanH0_exact q11EdgeS000G019082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08AtanDown = N3.frac (32576304035) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P08AtanUp = N3.frac (8144076009) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G019082P08AtanH0 = N3.frac (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fad573a4abef2a1
  have hBridge7 : q11EdgeS000G019082P08AtanP6 = N3.frac (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_85ff7b0a4ff483ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32576304035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32576304035 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (32576304035 : Int) * (162634165777708954659610630017796626991632169658283650135614770945083727983092431850965455026379485372393454081804374567963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (5298020030853239132733505818177640381676896959674950243087355759943931811308456399484568471221457060777924355812671067318984458630705 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanH0) = N3.frac (5298020030853239132733505818177640381676896959674950243087355759943931811308456399484568471221457060777924355812671067318984458630705) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32576304035 : Int) * (1428307495753238067324592386246540729336432866462337687843678858044571225710205193003726027727171603443117788402817383056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) = N3.frac (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) / (13 : Rat)) = N3.frac (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((5298020030853239132733505818177640381676896959674950243087355759943931811308456399484568471221457060777924355812671067318984458630705 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanH0) - ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) / (13 : Rat))) = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((5298020030853239132733505818177640381676896959674950243087355759943931811308456399484568471221457060777924355812671067318984458630705 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46528979237126954616901720606813463265874280860243667396034606032561557829948253169525233967083182184381457903326976121036182625732421875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (83263871705741675867207968878596439489968742123141568474991752881783836578543347943099211951981525818629914604531622998680691467083106091873435710614810121165 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanH0) + ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) / (13 : Rat))) = N3.frac (83263871705741675867207968878596439489968742123141568474991752881783836578543347943099211951981525818629914604531622998680691467083106091873435710614810121165) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8144076009 : Int) * 1099511627776 - (32576304035 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P08AtanUp - q11EdgeS000G019082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((83263871705741675867207968878596439489968742123141568474991752881783836578543347943099211951981525818629914604531622998680691467083106091873435710614810121165 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanH0) + ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P08AtanUp - q11EdgeS000G019082P08AtanDown)) = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P08AtanSeries.lo = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6015a590fb90c767
  have hBridge52 : q11EdgeS000G019082P08AtanSeries.hi = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9b80f67da3ab1e
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanH0) - ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) / (13 : Rat))) = q11EdgeS000G019082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanH0) + ((q11EdgeS000G019082P08AtanDown * q11EdgeS000G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P08AtanUp - q11EdgeS000G019082P08AtanDown)) = q11EdgeS000G019082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1adae3b4a498c7bb : q11EdgeS000G019082P08AtanShifted.lo = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76a2e1a4f1e05cb8 : q11EdgeS000G019082P08AtanShifted.hi = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanShifted_exact : atanS q11EdgeS000G019082P08AtanReduced = q11EdgeS000G019082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P08AtanReduced q11EdgeS000G019082P08AtanRatio q11EdgeS000G019082P08AtanIndex q11EdgeS000G019082P08AtanSeries q11EdgeS000G019082P08AtanShifted
    q11EdgeS000G019082P08AtanIndex_exact q11EdgeS000G019082P08AtanRatio_exact q11EdgeS000G019082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08AtanSeries.lo = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6015a590fb90c767
  have hBridge5 : q11EdgeS000G019082P08AtanSeries.hi = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9b80f67da3ab1e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P08AtanSeries.lo) = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P08AtanSeries.hi) = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P08AtanShifted.lo = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1adae3b4a498c7bb
  have hBridge17 : q11EdgeS000G019082P08AtanShifted.hi = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76a2e1a4f1e05cb8
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P08AtanSeries.lo) = q11EdgeS000G019082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P08AtanSeries.hi) = q11EdgeS000G019082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_244f5d604aedb384 : q11EdgeS000G019082P08AtanPositive.lo = N3.frac (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9036435b3c0c1698 : q11EdgeS000G019082P08AtanPositive.hi = N3.frac (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P08AtanPositive_exact : atanP q11EdgeS000G019082P08AtanMagnitude = q11EdgeS000G019082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P08AtanMagnitude q11EdgeS000G019082P08AtanReduced q11EdgeS000G019082P08AtanShifted q11EdgeS000G019082P08AtanPositive
    q11EdgeS000G019082P08AtanReduced_exact q11EdgeS000G019082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08AtanMagnitude = N3.frac (361277106481795083551) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (361277106481795083551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350573197069295083550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P08AtanShifted.lo = N3.frac (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1adae3b4a498c7bb
  have hBridge24 : q11EdgeS000G019082P08AtanShifted.hi = N3.frac (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76a2e1a4f1e05cb8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (83263871708298387929916766516097967621169345327549670353834364254337486128476527397192599994860056517038914528911521255269123491234477983954772816280661775309 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P08AtanShifted.hi) = N3.frac (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (83263871705741675861345317494718443208239125326683072103491593493393134486642987582996455665408045919269735124679142043448627771263907100622876699772524964915 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P08AtanShifted.lo) = N3.frac (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P08AtanPositive.lo = N3.frac (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_244f5d604aedb384
  have hBridge46 : q11EdgeS000G019082P08AtanPositive.hi = N3.frac (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9036435b3c0c1698
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P08AtanShifted.hi) = q11EdgeS000G019082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P08AtanShifted.lo) = q11EdgeS000G019082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P08AtanValue_exact : atanI q11EdgeS000G019082P08AtanArgument = q11EdgeS000G019082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P08AtanArgument q11EdgeS000G019082P08AtanMagnitude q11EdgeS000G019082P08AtanPositive q11EdgeS000G019082P08AtanValue
    q11EdgeS000G019082P08AtanMagnitude_exact q11EdgeS000G019082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08AtanArgument = N3.frac (361277106481795083551) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (361277106481795083551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361277106481795083551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P08AtanPositive.lo = N3.frac (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_244f5d604aedb384
  have hBridge10 : q11EdgeS000G019082P08AtanPositive.hi = N3.frac (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9036435b3c0c1698
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1694542049136 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65371239017010579153798511909619177129563187399083910229206175739866214394906042916892564569185200515910835108277189675124683419692147737298770058635439563646613522703450112 rfl
  have hInt13 : (413175210742370482275335022945300869169353234429792241797319763141531684725670499271066185175178298406233000488082043724412403637766654495964882492008287324142444665961781187 : Int) * 1099511627776 < ((1694542049136 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 202719451769683440000281724260561193436979796171843096029475387307207143530636803128047255992306349954746784321769980140530209891415865953768836350934454836353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P08AtanPositive.lo) = N3.frac (1694542049136) 1099511627776 := root129_rdn_cert (1694542049136 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1694542049138 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65371241105598291996275029829443058443817273489011799269030948415324966478054811939879316780852885110124986921932922189397368807009792232374702636754629136898041201645584383 rfl
  have hInt17 : (413175210742614309340099725001279353113707831701424031087051927480405335225736179178567267023080473486006914850845134565051185177449484156396067583688581040439617719982286909 : Int) * 1099511627776 ≤ (1694542049138 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 202719449681095727157805206340737312122725710081915206989650614631748391447488034105060503780638665360532632508114247626257524504098221458692903772815265263101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G019082P08AtanPositive.hi) = N3.frac (1694542049138) 1099511627776 := root129_rup_cert (1694542049138 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P08AtanValue.lo = N3.frac (105908878071) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G019082P08AtanValue.hi = N3.frac (847271024569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694542049136 : Int) * 68719476736 = (105908878071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P08AtanPositive.lo) = q11EdgeS000G019082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694542049138 : Int) * 549755813888 = (847271024569 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P08AtanPositive.hi) = q11EdgeS000G019082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P08 : EV := ⟨⟨((-1028219310919 : Rat) / 1099511627776), ((-1028219308933 : Rat) / 1099511627776)⟩, ⟨((159710461199 : Rat) / 1099511627776), ((319420925833 : Rat) / 2199023255552)⟩, ⟨((105908878071 : Rat) / 68719476736), ((847271024569 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G019082P08AtU_exact : edge q11EdgeS000G019082P08U q11EdgeS000G019082Y = q11EdgeS000G019082P08 := by
  refine q11Edge082_exact q11EdgeS000G019082P08U q11EdgeS000G019082Y q11EdgeS000G019082P08LogArgument q11EdgeS000G019082P08AtanArgument q11EdgeS000G019082P08LogValue q11EdgeS000G019082P08AtanValue q11EdgeS000G019082P08
    q11EdgeS000G019082P08LogArgument_exact q11EdgeS000G019082P08AtanArgument_exact q11EdgeS000G019082P08LogValue_exact q11EdgeS000G019082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P08U = N3.frac (361277106481795083551) (312569913953867245000) := rfl
  have hBridge5 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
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
  have hInt17 : 0 < (312569913953867245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312569913953867244999 rfl
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (361277106481795083551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361277106481795083551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P08LogValue.lo = N3.frac (159710461199) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G019082P08LogValue.hi = N3.frac (319420925833) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159710461199 : Int) * (1099511627776 : Int) = (159710461199 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) = N3.frac (159710461199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319420925833 : Int) * (2199023255552 : Int) = (319420925833 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) = N3.frac (319420925833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P08AtanValue.lo = N3.frac (105908878071) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G019082P08AtanValue.hi = N3.frac (847271024569) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159710461199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939801166577 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939801166577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (26436481145016986978473738240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (361277106481795083551 : Int) * (-939801166577 : Int) * (26436481145016986978473738240000 : Int) = (-26117588163781082133407152590379 : Int) * 312569913953867245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) - (1 : Rat))) = N3.frac (-26117588163781082133407152590379) (26436481145016986978473738240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134247755814539387000061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (105908878071 : Int) * (134247755814539387000061952 : Int) = (7085243980321823395546875 : Int) * 62513982790773449 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.lo) = N3.frac (7085243980321823395546875) (134247755814539387000061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (26436481145016986978473738240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134247755814539387000061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343674254885220830720158597120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26117588163781082133407152590379 : Int) * 134247755814539387000061952 + (7085243980321823395546875 : Int) * 26436481145016986978473738240000) * (343674254885220830720158597120000 : Int) = (-321390421539530199841692983674927 : Int) * 26436481145016986978473738240000 * 134247755814539387000061952 := rfl
  have hBridge57 : ((q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.lo)) = N3.frac (-321390421539530199841692983674927) (343674254885220830720158597120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319420925833 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879602329719 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879602329719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (361277106481795083551 : Int) * (-1879602329719 : Int) * (687348509770441661440317194240000 : Int) = (-679057291017321274703619855352169 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) - (1 : Rat))) = N3.frac (-679057291017321274703619855352169) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (847271024569 : Int) * (1073982046516315096000495616 : Int) = (56681951842641486598203125 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.hi) = N3.frac (56681951842641486598203125) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-679057291017321274703619855352169 : Int) * 1073982046516315096000495616 + (56681951842641486598203125 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (-642780841838030723280769855352169 : Int) * 687348509770441661440317194240000 * 1073982046516315096000495616 := rfl
  have hBridge77 : ((q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.hi)) = N3.frac (-642780841838030723280769855352169) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343674254885220830720158597120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1028219310919 : Int) * 343674254885220830720158597120000 ≤ (-321390421539530199841692983674927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138870041975789261062957745307648 rfl
  have hInt80 : (-321390421539530199841692983674927 : Int) * 1099511627776 < ((-1028219310919 : Int)+1) * 343674254885220830720158597120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204804212909431569657200851812351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.lo))) = N3.frac (-1028219310919) 1099511627776 := root129_rdn_cert (-1028219310919 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1028219308933 : Int)-1) * 687348509770441661440317194240000 < (-642780841838030723280769855352169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417507809387857810515242417913855 rfl
  have hInt84 : (-642780841838030723280769855352169 : Int) * 1099511627776 ≤ (-1028219308933 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269840700382583850925074776326144 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.hi))) = N3.frac (-1028219308933) 1099511627776 := root129_rup_cert (-1028219308933 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P08.g.lo = N3.frac (-1028219310919) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1028219310919 : Int) * 1099511627776 = (-1028219310919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.lo))) = q11EdgeS000G019082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P08.g.hi = N3.frac (-1028219308933) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1028219308933 : Int) * 1099511627776 = (-1028219308933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P08AtanValue.hi))) = q11EdgeS000G019082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P08.l.lo = N3.frac (159710461199) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159710461199 : Int) * 1099511627776 = (159710461199 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.lo) = q11EdgeS000G019082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P08.l.hi = N3.frac (319420925833) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319420925833 : Int) * 2199023255552 = (319420925833 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P08LogValue.hi) = q11EdgeS000G019082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P08.a.lo = N3.frac (105908878071) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105908878071 : Int) * 68719476736 = (105908878071 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G019082P08AtanValue.lo = q11EdgeS000G019082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P08.a.hi = N3.frac (847271024569) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847271024569 : Int) * 549755813888 = (847271024569 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G019082P08AtanValue.hi = q11EdgeS000G019082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P08_exact : edge (q11EdgeS000G019082X - pinnedEdge 8) q11EdgeS000G019082Y = q11EdgeS000G019082P08 := by
  rw [q11EdgeS000G019082P08U_exact]
  exact q11EdgeS000G019082P08AtU_exact

end Li2Lean.P0.Q11Data
end
