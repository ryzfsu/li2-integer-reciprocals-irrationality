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
def q11EdgeS000G019082P02U : Rat := ((595704541947195517301 : Rat) / 312569913953867245000)
def q11EdgeS000G019082P02LogArgument : Rat := ((354978474973229029734435125677108990324601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082P02AtanArgument : Rat := ((595704541947195517301 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082P02U_exact : q11EdgeS000G019082X - pinnedEdge 2 = q11EdgeS000G019082P02U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (16 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (595704541947195517301 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 2) = N3.frac (595704541947195517301) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P02U = N3.frac (595704541947195517301) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595704541947195517301 : Int) * 312569913953867245000 = (595704541947195517301 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 2) = q11EdgeS000G019082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P02LogArgument_exact : q11EdgeS000G019082P02U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P02LogArgument := by
  have hBridge1 : q11EdgeS000G019082P02U = N3.frac (595704541947195517301) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595704541947195517301 : Int) * (595704541947195517301 : Int) * (97699951109127973476262091083890025000000 : Int) = (354863901296518023639278875677108990324601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082P02U * q11EdgeS000G019082P02U) = N3.frac (354863901296518023639278875677108990324601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02U ^ 2) = (q11EdgeS000G019082P02U * q11EdgeS000G019082P02U) := pow_two q11EdgeS000G019082P02U
  have hBridge8 : (q11EdgeS000G019082P02U ^ 2) = N3.frac (354863901296518023639278875677108990324601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354863901296518023639278875677108990324601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (354978474973229029734435125677108990324601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P02U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (354978474973229029734435125677108990324601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P02LogArgument = N3.frac (354978474973229029734435125677108990324601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354978474973229029734435125677108990324601 : Int) * 97699951109127973476262091083890025000000 = (354978474973229029734435125677108990324601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P02U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P02AtanArgument_exact : q11EdgeS000G019082P02U / q11EdgeS000G019082Y = q11EdgeS000G019082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P02U = N3.frac (595704541947195517301) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595704541947195517301 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (595704541947195517301 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P02U / q11EdgeS000G019082Y) = N3.frac (595704541947195517301) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P02AtanArgument = N3.frac (595704541947195517301) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595704541947195517301 : Int) * 10703909412500000000 = (595704541947195517301 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P02U / q11EdgeS000G019082Y) = q11EdgeS000G019082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P02LogK : Int := 2
def q11EdgeS000G019082P02LogDown : Rat := ((998728649329 : Rat) / 1099511627776)
def q11EdgeS000G019082P02LogUp : Rat := ((499364324665 : Rat) / 549755813888)
def q11EdgeS000G019082P02LogY : Rat := ((-100782978447 : Rat) / 2098240277105)
theorem q11EdgeS000G019082P02LogK_exact : logRed q11EdgeS000G019082P02LogArgument = q11EdgeS000G019082P02LogK := by
  have hBridge1 : q11EdgeS000G019082P02LogArgument = N3.frac (354978474973229029734435125677108990324601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-25784689508727551693709870676836861164599 : Int) * 354978474973229029734435125677108990324601 + (93684896006167715356217388299056795383036 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P02LogArgument.num = (354978474973229029734435125677108990324601 : Int) ∧ q11EdgeS000G019082P02LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (-25784689508727551693709870676836861164599) (93684896006167715356217388299056795383036) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 354978474973229029734435125677108990324601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (354978474973229029734435125677108990324601 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 354978474973229029734435125677108990324601 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354978474973229029734435125677108990324601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (354978474973229029734435125677108990324601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P02LogArgument / pow2z (2 : Int)) = N3.frac (354978474973229029734435125677108990324601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390799804436511893905048364335560100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390799804436511893905048364335560099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (354978474973229029734435125677108990324601 : Int) * 3 ≤ (4 : Int) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498263792826360486416888080310913429026197 rfl
  have hBridge42 : (q11EdgeS000G019082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390799804436511893905048364335560100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390799804436511893905048364335560099999999 rfl
  have hInt45 : (2 : Int) * 390799804436511893905048364335560100000000 ≤ (354978474973229029734435125677108990324601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283335816046663301393208648360206770973803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 354978474973229029734435125677108990324601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G019082P02LogDown_exact : rdn (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK) = q11EdgeS000G019082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogArgument = N3.frac (354978474973229029734435125677108990324601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354978474973229029734435125677108990324601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (354978474973229029734435125677108990324601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK) = N3.frac (354978474973229029734435125677108990324601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390799804436511893905048364335560100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998728649329 : Int) * 390799804436511893905048364335560100000000 ≤ (354978474973229029734435125677108990324601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342262774333169745834606935861707227717376 rfl
  have hInt18 : (354978474973229029734435125677108990324601 : Int) * 1099511627776 < ((998728649329 : Int)+1) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48537030103342148070441428473852872282623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK)) = N3.frac (998728649329) 1099511627776 := root129_rdn_cert (998728649329 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P02LogDown = N3.frac (998728649329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998728649329 : Int) * 1099511627776 = (998728649329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK)) = q11EdgeS000G019082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P02LogUp_exact : rup (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK) = q11EdgeS000G019082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogArgument = N3.frac (354978474973229029734435125677108990324601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390799804436511893905048364335560100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354978474973229029734435125677108990324601 : Int) * 1 * (390799804436511893905048364335560100000000 : Int) = (354978474973229029734435125677108990324601 : Int) * 97699951109127973476262091083890025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK) = N3.frac (354978474973229029734435125677108990324601) (390799804436511893905048364335560100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390799804436511893905048364335560100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998728649330 : Int)-1) * 390799804436511893905048364335560100000000 < (354978474973229029734435125677108990324601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342262774333169745834606935861707227717375 rfl
  have hInt18 : (354978474973229029734435125677108990324601 : Int) * 1099511627776 ≤ (998728649330 : Int) * 390799804436511893905048364335560100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48537030103342148070441428473852872282624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK)) = N3.frac (998728649330) 1099511627776 := root129_rup_cert (998728649330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P02LogUp = N3.frac (499364324665) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998728649330 : Int) * 549755813888 = (499364324665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P02LogArgument / pow2z q11EdgeS000G019082P02LogK)) = q11EdgeS000G019082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P02LogY_exact : logCoordinate q11EdgeS000G019082P02LogDown = q11EdgeS000G019082P02LogY := by
  have hBridge1 : q11EdgeS000G019082P02LogDown = N3.frac (998728649329) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998728649329 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100782978447 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P02LogDown - (1 : Rat)) = N3.frac (-100782978447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998728649329 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098240277105 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P02LogDown + (1 : Rat)) = N3.frac (2098240277105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100782978447 : Int) * 1099511627776 * (2098240277105 : Int) = (-100782978447 : Int) * 1099511627776 * (2098240277105 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P02LogDown - (1 : Rat)) / (q11EdgeS000G019082P02LogDown + (1 : Rat))) = N3.frac (-100782978447) (2098240277105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P02LogDown = ((q11EdgeS000G019082P02LogDown - (1 : Rat)) / (q11EdgeS000G019082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P02LogDown = N3.frac (-100782978447) (2098240277105) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt23 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100782978447 : Int) * 2098240277105 = (-100782978447 : Int) * 2098240277105 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P02LogDown = q11EdgeS000G019082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P02LogH0 : Rat := ((18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524 : Rat) / 18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875)
def q11EdgeS000G019082P02LogH1 : Rat := ((4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283 : Rat) / 12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625)
def q11EdgeS000G019082P02LogH2 : Rat := ((188048716932148137028209680633183978655220656467357291072353425196653827104 : Rat) / 938693911993357753693063235384238374249274806228243988536750593464433296875)
def q11EdgeS000G019082P02LogH3 : Rat := ((30513750506494379833688886990427816553723389316881 : Rat) / 213212941876028729084369006317450965514947320556875)
def q11EdgeS000G019082P02LogH4 : Rat := ((48520149743824175257777556 : Rat) / 435858613786101051530921475)
def q11EdgeS000G019082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P02LogP1 : Rat := ((10157208744648466531809 : Rat) / 4402612260465667187181025)
def q11EdgeS000G019082P02LogP2 : Rat := ((103168889482363277390583966718668392808812481 : Rat) / 19382994716002611734942636937950087774086120050625)
def q11EdgeS000G019082P02LogP3 : Rat := ((1047907946425931486849351101783558195845353626969012569565902708129 : Rat) / 85335810181214341244823930489476215840843164202567635321522781224039390625)
def q11EdgeS000G019082P02LogP4 : Rat := ((10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361 : Rat) / 375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625)
def q11EdgeS000G019082P02LogP5 : Rat := ((108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049 : Rat) / 1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625)
def q11EdgeS000G019082P02LogP6 : Rat := ((1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641 : Rat) / 7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625)
theorem q11EdgeS000G019082P02LogH6_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 6 0 = q11EdgeS000G019082P02LogH6 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P02LogH5_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 5 1 = q11EdgeS000G019082P02LogH5 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10157208744648466531809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4402612260465667187181025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH6)) = q11EdgeS000G019082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 5 0 q11EdgeS000G019082P02LogH6 q11EdgeS000G019082P02LogH5 q11EdgeS000G019082P02LogH6_exact hBridge32
theorem q11EdgeS000G019082P02LogH4_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 4 2 = q11EdgeS000G019082P02LogH4 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH4 = N3.frac (48520149743824175257777556) (435858613786101051530921475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48428734865122339058991275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10157208744648466531809 : Int) * (1 : Int) * (48428734865122339058991275 : Int) = (10157208744648466531809 : Int) * 4402612260465667187181025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH5) = N3.frac (10157208744648466531809) (48428734865122339058991275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48428734865122339058991275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435858613786101051530921475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48428734865122339058991275 + (10157208744648466531809 : Int) * 9) * (435858613786101051530921475 : Int) = (48520149743824175257777556 : Int) * 9 * 48428734865122339058991275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH5)) = N3.frac (48520149743824175257777556) (435858613786101051530921475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435858613786101051530921475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435858613786101051530921475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48520149743824175257777556 : Int) * 435858613786101051530921475 = (48520149743824175257777556 : Int) * 435858613786101051530921475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH5)) = q11EdgeS000G019082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 4 1 q11EdgeS000G019082P02LogH5 q11EdgeS000G019082P02LogH4 q11EdgeS000G019082P02LogH5_exact hBridge32
theorem q11EdgeS000G019082P02LogH3_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 3 3 = q11EdgeS000G019082P02LogH3 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH3 = N3.frac (30513750506494379833688886990427816553723389316881) (213212941876028729084369006317450965514947320556875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P02LogH4 = N3.frac (48520149743824175257777556) (435858613786101051530921475) := rfl
  have hInt19 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435858613786101051530921475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213212941876028729084369006317450965514947320556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10157208744648466531809 : Int) * (48520149743824175257777556 : Int) * (213212941876028729084369006317450965514947320556875 : Int) = (54758809918847107350457516506250051588057808756 : Int) * 4402612260465667187181025 * 435858613786101051530921475 := rfl
  have hBridge23 : ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH4) = N3.frac (54758809918847107350457516506250051588057808756) (213212941876028729084369006317450965514947320556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213212941876028729084369006317450965514947320556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213212941876028729084369006317450965514947320556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213212941876028729084369006317450965514947320556875 + (54758809918847107350457516506250051588057808756 : Int) * 7) * (213212941876028729084369006317450965514947320556875 : Int) = (30513750506494379833688886990427816553723389316881 : Int) * 7 * 213212941876028729084369006317450965514947320556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH4)) = N3.frac (30513750506494379833688886990427816553723389316881) (213212941876028729084369006317450965514947320556875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213212941876028729084369006317450965514947320556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213212941876028729084369006317450965514947320556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30513750506494379833688886990427816553723389316881 : Int) * 213212941876028729084369006317450965514947320556875 = (30513750506494379833688886990427816553723389316881 : Int) * 213212941876028729084369006317450965514947320556875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH4)) = q11EdgeS000G019082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 3 2 q11EdgeS000G019082P02LogH4 q11EdgeS000G019082P02LogH3 q11EdgeS000G019082P02LogH4_exact hBridge32
theorem q11EdgeS000G019082P02LogH2_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 2 4 = q11EdgeS000G019082P02LogH2 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH2 = N3.frac (188048716932148137028209680633183978655220656467357291072353425196653827104) (938693911993357753693063235384238374249274806228243988536750593464433296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P02LogH3 = N3.frac (30513750506494379833688886990427816553723389316881) (213212941876028729084369006317450965514947320556875) := rfl
  have hInt19 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213212941876028729084369006317450965514947320556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10157208744648466531809 : Int) * (30513750506494379833688886990427816553723389316881 : Int) * (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) = (309934533476586289597033556336303805365695221708493365003306503767167729 : Int) * 4402612260465667187181025 * 213212941876028729084369006317450965514947320556875 := rfl
  have hBridge23 : ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH3) = N3.frac (309934533476586289597033556336303805365695221708493365003306503767167729) (938693911993357753693063235384238374249274806228243988536750593464433296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 938693911993357753693063235384238374249274806228243988536750593464433296875 + (309934533476586289597033556336303805365695221708493365003306503767167729 : Int) * 5) * (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) = (188048716932148137028209680633183978655220656467357291072353425196653827104 : Int) * 5 * 938693911993357753693063235384238374249274806228243988536750593464433296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH3)) = N3.frac (188048716932148137028209680633183978655220656467357291072353425196653827104) (938693911993357753693063235384238374249274806228243988536750593464433296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188048716932148137028209680633183978655220656467357291072353425196653827104 : Int) * 938693911993357753693063235384238374249274806228243988536750593464433296875 = (188048716932148137028209680633183978655220656467357291072353425196653827104 : Int) * 938693911993357753693063235384238374249274806228243988536750593464433296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH3)) = q11EdgeS000G019082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 2 3 q11EdgeS000G019082P02LogH3 q11EdgeS000G019082P02LogH2 q11EdgeS000G019082P02LogH3_exact hBridge32
theorem q11EdgeS000G019082P02LogH1_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 1 5 = q11EdgeS000G019082P02LogH1 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH1 = N3.frac (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283) (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P02LogH2 = N3.frac (188048716932148137028209680633183978655220656467357291072353425196653827104) (938693911993357753693063235384238374249274806228243988536750593464433296875) := rfl
  have hInt19 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (938693911993357753693063235384238374249274806228243988536750593464433296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4132705325766436838597040010323398882829109478069136129707949053237826669778123201586816178191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10157208744648466531809 : Int) * (188048716932148137028209680633183978655220656467357291072353425196653827104 : Int) * (4132705325766436838597040010323398882829109478069136129707949053237826669778123201586816178191796875 : Int) = (1910050072043139211406364019587727388154156942875236450323264755427140516322589018430097602351136 : Int) * 4402612260465667187181025 * 938693911993357753693063235384238374249274806228243988536750593464433296875 := rfl
  have hBridge23 : ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH2) = N3.frac (1910050072043139211406364019587727388154156942875236450323264755427140516322589018430097602351136) (4132705325766436838597040010323398882829109478069136129707949053237826669778123201586816178191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4132705325766436838597040010323398882829109478069136129707949053237826669778123201586816178191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4132705325766436838597040010323398882829109478069136129707949053237826669778123201586816178191796875 + (1910050072043139211406364019587727388154156942875236450323264755427140516322589018430097602351136 : Int) * 3) * (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 : Int) = (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283 : Int) * 3 * 4132705325766436838597040010323398882829109478069136129707949053237826669778123201586816178191796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH2)) = N3.frac (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283) (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283 : Int) * 12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 = (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283 : Int) * 12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH2)) = q11EdgeS000G019082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 1 4 q11EdgeS000G019082P02LogH2 q11EdgeS000G019082P02LogH1 q11EdgeS000G019082P02LogH2_exact hBridge32
theorem q11EdgeS000G019082P02LogH0_exact : hsum (q11EdgeS000G019082P02LogY ^ 2) 0 6 = q11EdgeS000G019082P02LogH0 := by
  have hBridge1 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt2 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge6 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge8 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P02LogH0 = N3.frac (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524) (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P02LogH1 = N3.frac (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283) (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625) := rfl
  have hInt19 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10157208744648466531809 : Int) * (4138435475982566256231259102382162064993571948897761839058918847504108091327090968642106470998850283 : Int) * (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) = (14011651001937853623192410765857175193784276129176938321099737283050712006199617093545922322149632555282405078347816050649 : Int) * 4402612260465667187181025 * 12398115977299310515791120030970196648487328434207408389123847159713480009334369604760448534575390625 := rfl
  have hBridge23 : ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH1) = N3.frac (14011651001937853623192410765857175193784276129176938321099737283050712006199617093545922322149632555282405078347816050649) (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 + (14011651001937853623192410765857175193784276129176938321099737283050712006199617093545922322149632555282405078347816050649 : Int) * 1) * (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) = (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524 : Int) * 1 * 18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH1)) = N3.frac (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524) (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524 : Int) * 18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 = (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524 : Int) * 18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P02LogY ^ 2) * q11EdgeS000G019082P02LogH1)) = q11EdgeS000G019082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 0 5 q11EdgeS000G019082P02LogH1 q11EdgeS000G019082P02LogH0 q11EdgeS000G019082P02LogH1_exact hBridge32
theorem q11EdgeS000G019082P02LogP0_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P02LogP0 := by
  have hBridge1 : q11EdgeS000G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P02LogP1_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P02LogP1 := by
  have hBridge1 : q11EdgeS000G019082P02LogP1 = N3.frac (10157208744648466531809) (4402612260465667187181025) := rfl
  have hBridge2 : q11EdgeS000G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt4 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge8 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge10 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10157208744648466531809 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 1 * 4402612260465667187181025 := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogP0 * (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10157208744648466531809 : Int) * 4402612260465667187181025 = (10157208744648466531809 : Int) * 4402612260465667187181025 := rfl
  have hBridge19 : (q11EdgeS000G019082P02LogP0 * (q11EdgeS000G019082P02LogY ^ 2)) = q11EdgeS000G019082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 0 q11EdgeS000G019082P02LogP0 q11EdgeS000G019082P02LogP1 q11EdgeS000G019082P02LogP0_exact hBridge19
theorem q11EdgeS000G019082P02LogP2_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P02LogP2 := by
  have hBridge1 : q11EdgeS000G019082P02LogP2 = N3.frac (103168889482363277390583966718668392808812481) (19382994716002611734942636937950087774086120050625) := rfl
  have hBridge2 : q11EdgeS000G019082P02LogP1 = N3.frac (10157208744648466531809) (4402612260465667187181025) := rfl
  have hBridge3 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt4 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge8 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge10 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge9.trans hBridge8
  have hInt11 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19382994716002611734942636937950087774086120050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10157208744648466531809 : Int) * (10157208744648466531809 : Int) * (19382994716002611734942636937950087774086120050625 : Int) = (103168889482363277390583966718668392808812481 : Int) * 4402612260465667187181025 * 4402612260465667187181025 := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogP1 * (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (103168889482363277390583966718668392808812481) (19382994716002611734942636937950087774086120050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19382994716002611734942636937950087774086120050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19382994716002611734942636937950087774086120050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103168889482363277390583966718668392808812481 : Int) * 19382994716002611734942636937950087774086120050625 = (103168889482363277390583966718668392808812481 : Int) * 19382994716002611734942636937950087774086120050625 := rfl
  have hBridge19 : (q11EdgeS000G019082P02LogP1 * (q11EdgeS000G019082P02LogY ^ 2)) = q11EdgeS000G019082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 1 q11EdgeS000G019082P02LogP1 q11EdgeS000G019082P02LogP2 q11EdgeS000G019082P02LogP1_exact hBridge19
theorem q11EdgeS000G019082P02LogP3_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P02LogP3 := by
  have hBridge1 : q11EdgeS000G019082P02LogP3 = N3.frac (1047907946425931486849351101783558195845353626969012569565902708129) (85335810181214341244823930489476215840843164202567635321522781224039390625) := rfl
  have hBridge2 : q11EdgeS000G019082P02LogP2 = N3.frac (103168889482363277390583966718668392808812481) (19382994716002611734942636937950087774086120050625) := rfl
  have hBridge3 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt4 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge8 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge10 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge9.trans hBridge8
  have hInt11 : (19382994716002611734942636937950087774086120050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85335810181214341244823930489476215840843164202567635321522781224039390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103168889482363277390583966718668392808812481 : Int) * (10157208744648466531809 : Int) * (85335810181214341244823930489476215840843164202567635321522781224039390625 : Int) = (1047907946425931486849351101783558195845353626969012569565902708129 : Int) * 19382994716002611734942636937950087774086120050625 * 4402612260465667187181025 := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogP2 * (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (1047907946425931486849351101783558195845353626969012569565902708129) (85335810181214341244823930489476215840843164202567635321522781224039390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85335810181214341244823930489476215840843164202567635321522781224039390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85335810181214341244823930489476215840843164202567635321522781224039390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1047907946425931486849351101783558195845353626969012569565902708129 : Int) * 85335810181214341244823930489476215840843164202567635321522781224039390625 = (1047907946425931486849351101783558195845353626969012569565902708129 : Int) * 85335810181214341244823930489476215840843164202567635321522781224039390625 := rfl
  have hBridge19 : (q11EdgeS000G019082P02LogP2 * (q11EdgeS000G019082P02LogY ^ 2)) = q11EdgeS000G019082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 2 q11EdgeS000G019082P02LogP2 q11EdgeS000G019082P02LogP3 q11EdgeS000G019082P02LogP2_exact hBridge19
theorem q11EdgeS000G019082P02LogP4_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P02LogP4 := by
  have hBridge1 : q11EdgeS000G019082P02LogP4 = N3.frac (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361) (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625) := rfl
  have hBridge2 : q11EdgeS000G019082P02LogP3 = N3.frac (1047907946425931486849351101783558195845353626969012569565902708129) (85335810181214341244823930489476215840843164202567635321522781224039390625) := rfl
  have hBridge3 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt4 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge8 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge10 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge9.trans hBridge8
  have hInt11 : (85335810181214341244823930489476215840843164202567635321522781224039390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047907946425931486849351101783558195845353626969012569565902708129 : Int) * (10157208744648466531809 : Int) * (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 : Int) = (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361 : Int) * 85335810181214341244823930489476215840843164202567635321522781224039390625 * 4402612260465667187181025 := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogP3 * (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361) (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361 : Int) * 375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 = (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361 : Int) * 375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P02LogP3 * (q11EdgeS000G019082P02LogY ^ 2)) = q11EdgeS000G019082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 3 q11EdgeS000G019082P02LogP3 q11EdgeS000G019082P02LogP4 q11EdgeS000G019082P02LogP3_exact hBridge19
theorem q11EdgeS000G019082P02LogP5_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P02LogP5 := by
  have hBridge1 : q11EdgeS000G019082P02LogP5 = N3.frac (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049) (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625) := rfl
  have hBridge2 : q11EdgeS000G019082P02LogP4 = N3.frac (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361) (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625) := rfl
  have hBridge3 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt4 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge8 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge10 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge9.trans hBridge8
  have hInt11 : (375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10643819757024088078245065190141440703709027269061122348028449980960886953778733421375361 : Int) * (10157208744648466531809 : Int) * (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 : Int) = (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049 : Int) * 375700484160585167145185455483945352984464498006285102700722641203438788161647563780619652562890625 * 4402612260465667187181025 := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogP4 * (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049) (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049 : Int) * 1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 = (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049 : Int) * 1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 := rfl
  have hBridge19 : (q11EdgeS000G019082P02LogP4 * (q11EdgeS000G019082P02LogY ^ 2)) = q11EdgeS000G019082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 4 q11EdgeS000G019082P02LogP4 q11EdgeS000G019082P02LogP5 q11EdgeS000G019082P02LogP4_exact hBridge19
theorem q11EdgeS000G019082P02LogP6_exact : (q11EdgeS000G019082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P02LogP6 := by
  have hBridge1 : q11EdgeS000G019082P02LogP6 = N3.frac (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641) (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625) := rfl
  have hBridge2 : q11EdgeS000G019082P02LogP5 = N3.frac (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049) (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625) := rfl
  have hBridge3 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hInt4 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge8 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge10 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge9.trans hBridge8
  have hInt11 : (1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108111499112507183730014455787125185359490978200342889859701456004045586116932613393036263404296620934435358049 : Int) * (10157208744648466531809 : Int) * (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 : Int) = (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641 : Int) * 1654063557828279453329151617490895305750410741722195195217527188868080138832826377433463861708409175623327790537619150390625 * 4402612260465667187181025 := rfl
  have hBridge15 : (q11EdgeS000G019082P02LogP5 * (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641) (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641 : Int) * 7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 = (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641 : Int) * 7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P02LogP5 * (q11EdgeS000G019082P02LogY ^ 2)) = q11EdgeS000G019082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02LogY ^ 2) 5 q11EdgeS000G019082P02LogP5 q11EdgeS000G019082P02LogP6 q11EdgeS000G019082P02LogP5_exact hBridge19
def q11EdgeS000G019082P02LogPositive : QI := ⟨((1418541628239 : Rat) / 1099511627776), ((1418541628241 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P02LogPositive_exact : logPos q11EdgeS000G019082P02LogArgument q11EdgeS000G019082P02LogK = q11EdgeS000G019082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P02LogArgument q11EdgeS000G019082P02LogK q11EdgeS000G019082P02LogDown q11EdgeS000G019082P02LogUp q11EdgeS000G019082P02LogY q11EdgeS000G019082P02LogH0 q11EdgeS000G019082P02LogP6 q11EdgeS000G019082P02LogPositive
    q11EdgeS000G019082P02LogDown_exact q11EdgeS000G019082P02LogUp_exact q11EdgeS000G019082P02LogY_exact q11EdgeS000G019082P02LogH0_exact q11EdgeS000G019082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02LogDown = N3.frac (998728649329) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P02LogUp = N3.frac (499364324665) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P02LogY = N3.frac (-100782978447) (2098240277105) := rfl
  have hBridge7 : q11EdgeS000G019082P02LogH0 = N3.frac (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524) (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875) := rfl
  have hBridge8 : q11EdgeS000G019082P02LogP6 = N3.frac (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641) (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998728649329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998728649328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098240277105 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098240277104 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100782978447 : Int) * 1 < (0 : Int) * 2098240277105 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100782978446 rfl
  have hBridge16 : q11EdgeS000G019082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082P02LogY) = N3.frac (100782978447) (2098240277105) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100782978447) (2098240277105))
  have hInt18 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100782978447 : Int) * (18208710787113011840243860203165705538448302435073324085713898814831932239167289768861648401114650564411888100992158470347524 : Int) * (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) = (-1835128106805267077648552770079730342450983794137732438195149844863545470787361414002587122534429838609059703712868466433042999891815228 : Int) * 2098240277105 * 18194699136111073986620667792399848363254518158944147147392799077548881527161090151768102478792500931856605695913810654296875 := rfl
  have hBridge22 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0) = N3.frac (-1835128106805267077648552770079730342450983794137732438195149844863545470787361414002587122534429838609059703712868466433042999891815228) (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1835128106805267077648552770079730342450983794137732438195149844863545470787361414002587122534429838609059703712868466433042999891815228 : Int) * (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) = (-3670256213610534155297105540159460684901967588275464876390299689727090941574722828005174245068859677218119407425736932866085999783630456 : Int) * 1 * 38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) = N3.frac (-3670256213610534155297105540159460684901967588275464876390299689727090941574722828005174245068859677218119407425736932866085999783630456) (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15279806393552344045256662841561098166497697418392442521341828336223672392141923472625660013057562016494376908718874332321647753102296850958738068905836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100782978447 : Int) * (1098111064182612895223476680495389761717754185310221562196389740315736204448603988316901374695553694846853086844524821869736162680641 : Int) * (15279806393552344045256662841561098166497697418392442521341828336223672392141923472625660013057562016494376908718874332321647753102296850958738068905836181640625 : Int) = (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * 2098240277105 * 7282200499284245220325554304201794218325601718238418097493604845136067266238372951445651261395440572818560783242902857536340654784304801621337890625 := rfl
  have hBridge32 : ((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) = N3.frac (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527) (15279806393552344045256662841561098166497697418392442521341828336223672392141923472625660013057562016494376908718874332321647753102296850958738068905836181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098240277105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100782978447 : Int) * (-100782978447 : Int) * (4402612260465667187181025 : Int) = (10157208744648466531809 : Int) * 2098240277105 * 2098240277105 := rfl
  have hBridge37 : (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) = N3.frac (10157208744648466531809) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082P02LogY ^ 2) = (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogY) := pow_two q11EdgeS000G019082P02LogY
  have hBridge39 : (q11EdgeS000G019082P02LogY ^ 2) = N3.frac (10157208744648466531809) (4402612260465667187181025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4402612260465667187181025 - (10157208744648466531809 : Int) * 1) * (4402612260465667187181025 : Int) = (4392455051721018720649216 : Int) * 1 * 4402612260465667187181025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2)) = N3.frac (4392455051721018720649216) (4402612260465667187181025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15279806393552344045256662841561098166497697418392442521341828336223672392141923472625660013057562016494376908718874332321647753102296850958738068905836181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4402612260465667187181025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15244554553523008872318335265919169097758348209795226308066735769964695614899028844784575895857098228548441504288227088320514164722295085399417238323200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4392455051721018720649216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * 4402612260465667187181025 * (15244554553523008872318335265919169097758348209795226308066735769964695614899028844784575895857098228548441504288227088320514164722295085399417238323200000000000 : Int) = (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * 15279806393552344045256662841561098166497697418392442521341828336223672392141923472625660013057562016494376908718874332321647753102296850958738068905836181640625 * (4392455051721018720649216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))) = N3.frac (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527) (15244554553523008872318335265919169097758348209795226308066735769964695614899028844784575895857098228548441504288227088320514164722295085399417238323200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15244554553523008872318335265919169097758348209795226308066735769964695614899028844784575895857098228548441504288227088320514164722295085399417238323200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * (7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 : Int) = (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * 1 * 15244554553523008872318335265919169097758348209795226308066735769964695614899028844784575895857098228548441504288227088320514164722295085399417238323200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2)))) = N3.frac (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527) (7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G019082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G019082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499364324665 : Int) * 1099511627776 - (998728649329 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G019082P02LogUp - q11EdgeS000G019082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998728649329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998728649329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998728649329 : Int) = (1 : Int) * 1099511627776 * (998728649329 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082P02LogUp - q11EdgeS000G019082P02LogDown) / q11EdgeS000G019082P02LogDown) = N3.frac (1) (998728649329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16769010008875309759550168792511086007534183030774748938873409346961165176388931729263033485442808051403285654717049797152565581194524593939358962155520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3670256213610534155297105540159460684901967588275464876390299689727090941574722828005174245068859677218119407425736932866085999783630456 : Int) * 7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 - (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * 38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875) * (16769010008875309759550168792511086007534183030774748938873409346961165176388931729263033485442808051403285654717049797152565581194524593939358962155520000000000 : Int) = (-1612143544658405157159497431512468324121184543526473453709032761992551138168544419114091147080357869824092407774885423691440088295074696514708200320327398730209 : Int) * 38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 * 7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) = N3.frac (-1612143544658405157159497431512468324121184543526473453709032761992551138168544419114091147080357869824092407774885423691440088295074696514708200320327398730209) (16769010008875309759550168792511086007534183030774748938873409346961165176388931729263033485442808051403285654717049797152565581194524593939358962155520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16769010008875309759550168792511086007534183030774748938873409346961165176388931729263033485442808051403285654717049797152565581194524593939358962155520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1612143544658405157159497431512468324121184543526473453709032761992551138168544419114091147080357869824092407774885423691440088295074696514708200320327398730209 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16769010008875309759550168792511086007534183030774748938873409346961165176388931729263033485442808051403285654717049797152565581194524593939358962155520000000000) * (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 : Int) = (1056378929307052915128455477615221616997693630518902443916509503187838013537283979020517121583628190975170059571727117182727411374462775916963883367700424518291029265091 : Int) * 16769010008875309759550168792511086007534183030774748938873409346961165176388931729263033485442808051403285654717049797152565581194524593939358962155520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogK : Rat) * L2.lo)) = N3.frac (1056378929307052915128455477615221616997693630518902443916509503187838013537283979020517121583628190975170059571727117182727411374462775916963883367700424518291029265091) (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3670256213610534155297105540159460684901967588275464876390299689727090941574722828005174245068859677218119407425736932866085999783630456 : Int) * 7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 + (110670903713928509091451919538773971638064885755364103711633417179452768867881241273780511051766659214481609617227164362454133925019527647144527 : Int) * 38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875) * (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 : Int) = (-8060717723292023351037605451135141608663692864604991231117677191952474034907544147609540642014481325949218900007924399861788862477757508582594651172028756471451 : Int) * 38176850557195803993746107051245206442675140881466221744763362014757753559733301384019789850801614541054775057518915433468376358935546875 * 7622277276761504436159167632959584548879174104897613154033367884982347807449514422392287947928549114274220752144113544160257082361147542699708619161600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) = N3.frac (-8060717723292023351037605451135141608663692864604991231117677191952474034907544147609540642014481325949218900007924399861788862477757508582594651172028756471451) (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998728649329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8060717723292023351037605451135141608663692864604991231117677191952474034907544147609540642014481325949218900007924399861788862477757508582594651172028756471451 : Int) * 998728649329 + (1 : Int) * 83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000) * (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 : Int) = (-8060717723208071568838598549056899960887737327837985417952575094072183372961998818507981800708125340323114245242956306054848569005431702342928612797628756471451 : Int) * 83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 * 998728649329 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogUp - q11EdgeS000G019082P02LogDown) / q11EdgeS000G019082P02LogDown)) = N3.frac (-8060717723208071568838598549056899960887737327837985417952575094072183372961998818507981800708125340323114245242956306054848569005431702342928612797628756471451) (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8060717723208071568838598549056899960887737327837985417952575094072183372961998818507981800708125340323114245242956306054848569005431702342928612797628756471451 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000) * (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 : Int) = (1056378929307872780530082222816336800174585105887256864919126012428055980405149773654619519888877735175267502232722223558863980993770513008781637709653095251874892444989 : Int) * 83845050044376548797750843962555430037670915153873744694367046734805825881944658646315167427214040257016428273585248985762827905972622969696794810777600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogUp - q11EdgeS000G019082P02LogDown) / q11EdgeS000G019082P02LogDown)) + ((q11EdgeS000G019082P02LogK : Rat) * L2.hi)) = N3.frac (1056378929307872780530082222816336800174585105887256864919126012428055980405149773654619519888877735175267502232722223558863980993770513008781637709653095251874892444989) (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418541628239 : Int) * 818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 ≤ (1056378929307052915128455477615221616997693630518902443916509503187838013537283979020517121583628190975170059571727117182727411374462775916963883367700424518291029265091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17845543643510520082779675424091526174590118488081565454859959213413198258693948203865778983747191646395767469253327064412776846282727680879456096390272958658422767616 rfl
  have hInt115 : (1056378929307052915128455477615221616997693630518902443916509503187838013537283979020517121583628190975170059571727117182727411374462775916963883367700424518291029265091 : Int) * 1099511627776 < ((1418541628239 : Int)+1) * 818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800953773196104214270255910147738845287039912311466722576068231556174945119671858889055777922639920238530289889977620062177339422981168507565805727609727041341577232383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogK : Rat) * L2.lo))) = N3.frac (1418541628239) 1099511627776 := root129_rdn_cert (1418541628239 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418541628241 : Int)-1) * 818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 < (1056378929307872780530082222816336800174585105887256864919126012428055980405149773654619519888877735175267502232722223558863980993770513008781637709653095251874892444989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100497769103742400184695635144618184670538722761413307226933524372181220133982422381374291408559117767024065706218564143621308672610278749706918905739708094779924414463 rfl
  have hInt119 : (1056378929307872780530082222816336800174585105887256864919126012428055980405149773654619519888877735175267502232722223558863980993770513008781637709653095251874892444989 : Int) * 1099511627776 ≤ (1418541628241 : Int) * 818799316839614734353035585571830371461630030799548288030928190769588143378365807092921556906387111884926057359230947126590116269263896188445261824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718301547735872334168339950427212186791091308038134980803994666397406923244383384711547265497827994117901991653012382982968807596653617438738342918260291905220075585536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogUp - q11EdgeS000G019082P02LogDown) / q11EdgeS000G019082P02LogDown)) + ((q11EdgeS000G019082P02LogK : Rat) * L2.hi))) = N3.frac (1418541628241) 1099511627776 := root129_rup_cert (1418541628241 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082P02LogPositive.lo = N3.frac (1418541628239) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082P02LogPositive.hi = N3.frac (1418541628241) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418541628239 : Int) * 1099511627776 = (1418541628239 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogK : Rat) * L2.lo))) = q11EdgeS000G019082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418541628241 : Int) * 1099511627776 = (1418541628241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082P02LogY * q11EdgeS000G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P02LogY) * q11EdgeS000G019082P02LogP6) / ((1 : Rat) - (q11EdgeS000G019082P02LogY ^ 2))))) + ((q11EdgeS000G019082P02LogUp - q11EdgeS000G019082P02LogDown) / q11EdgeS000G019082P02LogDown)) + ((q11EdgeS000G019082P02LogK : Rat) * L2.hi))) = q11EdgeS000G019082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082P02LogValue : QI := ⟨((1418541628239 : Rat) / 1099511627776), ((1418541628241 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P02LogValue_exact : logI q11EdgeS000G019082P02LogArgument = q11EdgeS000G019082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P02LogArgument q11EdgeS000G019082P02LogK q11EdgeS000G019082P02LogPositive q11EdgeS000G019082P02LogValue q11EdgeS000G019082P02LogK_exact q11EdgeS000G019082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02LogArgument = N3.frac (354978474973229029734435125677108990324601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (354978474973229029734435125677108990324601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354978474973229029734435125677108990324600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P02LogPositive.lo = N3.frac (1418541628239) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082P02LogPositive.hi = N3.frac (1418541628241) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082P02LogValue.lo = N3.frac (1418541628239) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082P02LogValue.hi = N3.frac (1418541628241) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418541628239 : Int) * 1099511627776 = (1418541628239 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082P02LogPositive.lo = q11EdgeS000G019082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418541628241 : Int) * 1099511627776 = (1418541628241 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082P02LogPositive.hi = q11EdgeS000G019082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P02AtanMagnitude : Rat := ((595704541947195517301 : Rat) / 10703909412500000000)
def q11EdgeS000G019082P02AtanReduced : Rat := ((10703909412500000000 : Rat) / 595704541947195517301)
def q11EdgeS000G019082P02AtanRatio : Rat := ((10703909412500000000 : Rat) / 595704541947195517301)
def q11EdgeS000G019082P02AtanDown : Rat := ((4939140141 : Rat) / 274877906944)
def q11EdgeS000G019082P02AtanUp : Rat := ((19756560565 : Rat) / 1099511627776)
def q11EdgeS000G019082P02AtanIndex : Nat := 0
theorem q11EdgeS000G019082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P02AtanArgument = q11EdgeS000G019082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P02AtanArgument = N3.frac (595704541947195517301) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (595704541947195517301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595704541947195517301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P02AtanMagnitude = N3.frac (595704541947195517301) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595704541947195517301 : Int) * 10703909412500000000 = (595704541947195517301 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082P02AtanArgument = q11EdgeS000G019082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P02AtanMagnitude = q11EdgeS000G019082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P02AtanMagnitude = N3.frac (595704541947195517301) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (595704541947195517301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585000632534695517300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (595704541947195517301 : Int) = (10703909412500000000 : Int) * 1 * (595704541947195517301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P02AtanMagnitude) = N3.frac (10703909412500000000) (595704541947195517301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P02AtanReduced = N3.frac (10703909412500000000) (595704541947195517301) := rfl
  have hInt14 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 595704541947195517301 = (10703909412500000000 : Int) * 595704541947195517301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P02AtanMagnitude) = q11EdgeS000G019082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P02AtanIndex_exact : atIdx q11EdgeS000G019082P02AtanReduced = q11EdgeS000G019082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P02AtanReduced = N3.frac (10703909412500000000) (595704541947195517301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595704541947195517301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595704541947195517300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 595704541947195517301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510073266647195517300 rfl
  have hBridge13 : q11EdgeS000G019082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P02AtanIndex]
theorem q11EdgeS000G019082P02AtanRatio_exact : (q11EdgeS000G019082P02AtanReduced - (q11EdgeS000G019082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P02AtanReduced * ((q11EdgeS000G019082P02AtanIndex : Rat) / 4)) = q11EdgeS000G019082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P02AtanReduced = N3.frac (10703909412500000000) (595704541947195517301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 595704541947195517301) * (595704541947195517301 : Int) = (10703909412500000000 : Int) * 595704541947195517301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P02AtanReduced - ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (595704541947195517301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595704541947195517301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P02AtanReduced * ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P02AtanReduced * ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (595704541947195517301 : Int) = (10703909412500000000 : Int) * 595704541947195517301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P02AtanReduced - ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P02AtanReduced * ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (595704541947195517301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P02AtanRatio = N3.frac (10703909412500000000) (595704541947195517301) := rfl
  have hInt35 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595704541947195517301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 595704541947195517301 = (10703909412500000000 : Int) * 595704541947195517301 := rfl
  have hBridge38 : ((q11EdgeS000G019082P02AtanReduced - ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P02AtanReduced * ((q11EdgeS000G019082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P02AtanDown_exact : rdn q11EdgeS000G019082P02AtanRatio = q11EdgeS000G019082P02AtanDown := by
  have hBridge1 : q11EdgeS000G019082P02AtanRatio = N3.frac (10703909412500000000) (595704541947195517301) := rfl
  have hInt2 : 0 < (595704541947195517301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19756560564 : Int) * 595704541947195517301 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475076114093483682236 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((19756560564 : Int)+1) * 595704541947195517301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120628427853711835064 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P02AtanRatio) = N3.frac (19756560564) 1099511627776 := root129_rdn_cert (19756560564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19756560564 : Int) * 274877906944 = (4939140141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P02AtanRatio) = q11EdgeS000G019082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P02AtanUp_exact : rup q11EdgeS000G019082P02AtanRatio = q11EdgeS000G019082P02AtanUp := by
  have hBridge1 : q11EdgeS000G019082P02AtanRatio = N3.frac (10703909412500000000) (595704541947195517301) := rfl
  have hInt2 : 0 < (595704541947195517301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19756560565 : Int)-1) * 595704541947195517301 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475076114093483682235 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (19756560565 : Int) * 595704541947195517301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120628427853711835065 rfl
  have hBridge5 : (rup q11EdgeS000G019082P02AtanRatio) = N3.frac (19756560565) 1099511627776 := root129_rup_cert (19756560565 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P02AtanUp = N3.frac (19756560565) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19756560565 : Int) * 1099511627776 = (19756560565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P02AtanRatio) = q11EdgeS000G019082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P02AtanH0 : Rat := ((948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G019082P02AtanH1 : Rat := ((12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G019082P02AtanH2 : Rat := ((33206996288254809185199207330032373539149723474400984714257891286040437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G019082P02AtanH3 : Rat := ((62783132685198145347055722075762036809687010935 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G019082P02AtanH4 : Rat := ((830916945037065620111567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G019082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P02AtanP1 : Rat := ((24395105332437499881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G019082P02AtanP2 : Rat := ((595121164180720541583656337129875014161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G019082P02AtanP3 : Rat := ((14518043485751508534099029133409708733491802806692310814841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G019082P02AtanP4 : Rat := ((354169200055816134164611839607705334553055126322979481284932295817319950533921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G019082P02AtanP5 : Rat := ((8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G019082P02AtanP6 : Rat := ((210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G019082P02AtanH6_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 6 0 = q11EdgeS000G019082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P02AtanH5_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 5 1 = q11EdgeS000G019082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24395105332437499881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH6)) = q11EdgeS000G019082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P02AtanDown ^ 2) 5 0 q11EdgeS000G019082P02AtanH6 q11EdgeS000G019082P02AtanH5 q11EdgeS000G019082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fddadf53e53b0fc1 : q11EdgeS000G019082P02AtanH4 = N3.frac (830916945037065620111567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanH4_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 4 2 = q11EdgeS000G019082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH4 = N3.frac (830916945037065620111567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fddadf53e53b0fc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24395105332437499881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-24395105332437499881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH5) = N3.frac (-24395105332437499881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-24395105332437499881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830916945037065620111567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH5)) = N3.frac (830916945037065620111567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830916945037065620111567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830916945037065620111567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH5)) = q11EdgeS000G019082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P02AtanDown ^ 2) 4 1 q11EdgeS000G019082P02AtanH5 q11EdgeS000G019082P02AtanH4 q11EdgeS000G019082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12d8db3cda7fae6b : q11EdgeS000G019082P02AtanH3 = N3.frac (62783132685198145347055722075762036809687010935) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanH3_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 3 3 = q11EdgeS000G019082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH3 = N3.frac (62783132685198145347055722075762036809687010935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_12d8db3cda7fae6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P02AtanH4 = N3.frac (830916945037065620111567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fddadf53e53b0fc1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24395105332437499881 : Int) * (830916945037065620111567 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-2252256266298488501265797145107027307691503 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH4) = N3.frac (-2252256266298488501265797145107027307691503) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-2252256266298488501265797145107027307691503 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62783132685198145347055722075762036809687010935 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH4)) = N3.frac (62783132685198145347055722075762036809687010935) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62783132685198145347055722075762036809687010935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62783132685198145347055722075762036809687010935 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH4)) = q11EdgeS000G019082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P02AtanDown ^ 2) 3 2 q11EdgeS000G019082P02AtanH4 q11EdgeS000G019082P02AtanH3 q11EdgeS000G019082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4d2799c722f7632 : q11EdgeS000G019082P02AtanH2 = N3.frac (33206996288254809185199207330032373539149723474400984714257891286040437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanH2_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 2 4 = q11EdgeS000G019082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH2 = N3.frac (33206996288254809185199207330032373539149723474400984714257891286040437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b4d2799c722f7632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P02AtanH3 = N3.frac (62783132685198145347055722075762036809687010935) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_12d8db3cda7fae6b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-24395105332437499881 : Int) * (62783132685198145347055722075762036809687010935 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1531601134955808366111051435162290154247690833800116492351308198735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH3) = N3.frac (-1531601134955808366111051435162290154247690833800116492351308198735) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1531601134955808366111051435162290154247690833800116492351308198735 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33206996288254809185199207330032373539149723474400984714257891286040437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH3)) = N3.frac (33206996288254809185199207330032373539149723474400984714257891286040437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33206996288254809185199207330032373539149723474400984714257891286040437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33206996288254809185199207330032373539149723474400984714257891286040437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH3)) = q11EdgeS000G019082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P02AtanDown ^ 2) 2 3 q11EdgeS000G019082P02AtanH3 q11EdgeS000G019082P02AtanH2 q11EdgeS000G019082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b4bd244c664a08ad : q11EdgeS000G019082P02AtanH1 = N3.frac (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanH1_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 1 5 = q11EdgeS000G019082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH1 = N3.frac (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b4bd244c664a08ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P02AtanH2 = N3.frac (33206996288254809185199207330032373539149723474400984714257891286040437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b4d2799c722f7632
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-24395105332437499881 : Int) * (33206996288254809185199207330032373539149723474400984714257891286040437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-810088172225837161452974678935248599625710621026210580570076517493932048267263712148687997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH2) = N3.frac (-810088172225837161452974678935248599625710621026210580570076517493932048267263712148687997) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-810088172225837161452974678935248599625710621026210580570076517493932048267263712148687997 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH2)) = N3.frac (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH2)) = q11EdgeS000G019082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P02AtanDown ^ 2) 1 4 q11EdgeS000G019082P02AtanH2 q11EdgeS000G019082P02AtanH1 q11EdgeS000G019082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a030490d7ca1518 : q11EdgeS000G019082P02AtanH0 = N3.frac (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanH0_exact : hsum (-q11EdgeS000G019082P02AtanDown ^ 2) 0 6 = q11EdgeS000G019082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge8 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (-24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P02AtanH0 = N3.frac (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1a030490d7ca1518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P02AtanH1 = N3.frac (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b4bd244c664a08ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-24395105332437499881 : Int) * (12545711349703756779929266516564963726278168173119088672176914938470507010397352318953281772169 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-102017983282126593621679781052525003404243195024755398095413815451899388596871932711279425407131838641663802203963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH1) = N3.frac (-102017983282126593621679781052525003404243195024755398095413815451899388596871932711279425407131838641663802203963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-102017983282126593621679781052525003404243195024755398095413815451899388596871932711279425407131838641663802203963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH1)) = N3.frac (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P02AtanDown ^ 2)) * q11EdgeS000G019082P02AtanH1)) = q11EdgeS000G019082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P02AtanDown ^ 2) 0 5 q11EdgeS000G019082P02AtanH1 q11EdgeS000G019082P02AtanH0 q11EdgeS000G019082P02AtanH1_exact hBridge33
theorem q11EdgeS000G019082P02AtanP0_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f7aa8a780f8a102 : q11EdgeS000G019082P02AtanP1 = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanP1_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP1 = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0f7aa8a780f8a102
  have hBridge2 : q11EdgeS000G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge10 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24395105332437499881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02AtanP0 * (q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24395105332437499881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (24395105332437499881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P02AtanP0 * (q11EdgeS000G019082P02AtanDown ^ 2)) = q11EdgeS000G019082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02AtanDown ^ 2) 0 q11EdgeS000G019082P02AtanP0 q11EdgeS000G019082P02AtanP1 q11EdgeS000G019082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57c52f09487605e7 : q11EdgeS000G019082P02AtanP2 = N3.frac (595121164180720541583656337129875014161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanP2_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP2 = N3.frac (595121164180720541583656337129875014161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57c52f09487605e7
  have hBridge2 : q11EdgeS000G019082P02AtanP1 = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0f7aa8a780f8a102
  have hBridge3 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge10 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24395105332437499881 : Int) * (24395105332437499881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (595121164180720541583656337129875014161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02AtanP1 * (q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (595121164180720541583656337129875014161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595121164180720541583656337129875014161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (595121164180720541583656337129875014161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P02AtanP1 * (q11EdgeS000G019082P02AtanDown ^ 2)) = q11EdgeS000G019082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02AtanDown ^ 2) 1 q11EdgeS000G019082P02AtanP1 q11EdgeS000G019082P02AtanP2 q11EdgeS000G019082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f825b3bf981990e0 : q11EdgeS000G019082P02AtanP3 = N3.frac (14518043485751508534099029133409708733491802806692310814841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanP3_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP3 = N3.frac (14518043485751508534099029133409708733491802806692310814841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f825b3bf981990e0
  have hBridge2 : q11EdgeS000G019082P02AtanP2 = N3.frac (595121164180720541583656337129875014161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57c52f09487605e7
  have hBridge3 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge10 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (595121164180720541583656337129875014161 : Int) * (24395105332437499881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (14518043485751508534099029133409708733491802806692310814841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02AtanP2 * (q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (14518043485751508534099029133409708733491802806692310814841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14518043485751508534099029133409708733491802806692310814841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (14518043485751508534099029133409708733491802806692310814841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P02AtanP2 * (q11EdgeS000G019082P02AtanDown ^ 2)) = q11EdgeS000G019082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02AtanDown ^ 2) 2 q11EdgeS000G019082P02AtanP2 q11EdgeS000G019082P02AtanP3 q11EdgeS000G019082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54346e742b355123 : q11EdgeS000G019082P02AtanP4 = N3.frac (354169200055816134164611839607705334553055126322979481284932295817319950533921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanP4_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP4 = N3.frac (354169200055816134164611839607705334553055126322979481284932295817319950533921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54346e742b355123
  have hBridge2 : q11EdgeS000G019082P02AtanP3 = N3.frac (14518043485751508534099029133409708733491802806692310814841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f825b3bf981990e0
  have hBridge3 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge10 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14518043485751508534099029133409708733491802806692310814841 : Int) * (24395105332437499881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (354169200055816134164611839607705334553055126322979481284932295817319950533921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02AtanP3 * (q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (354169200055816134164611839607705334553055126322979481284932295817319950533921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354169200055816134164611839607705334553055126322979481284932295817319950533921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (354169200055816134164611839607705334553055126322979481284932295817319950533921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P02AtanP3 * (q11EdgeS000G019082P02AtanDown ^ 2)) = q11EdgeS000G019082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02AtanDown ^ 2) 3 q11EdgeS000G019082P02AtanP3 q11EdgeS000G019082P02AtanP4 q11EdgeS000G019082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87fd68feae3163d9 : q11EdgeS000G019082P02AtanP5 = N3.frac (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanP5_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP5 = N3.frac (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87fd68feae3163d9
  have hBridge2 : q11EdgeS000G019082P02AtanP4 = N3.frac (354169200055816134164611839607705334553055126322979481284932295817319950533921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54346e742b355123
  have hBridge3 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge10 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354169200055816134164611839607705334553055126322979481284932295817319950533921 : Int) * (24395105332437499881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02AtanP4 * (q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P02AtanP4 * (q11EdgeS000G019082P02AtanDown ^ 2)) = q11EdgeS000G019082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02AtanDown ^ 2) 4 q11EdgeS000G019082P02AtanP4 q11EdgeS000G019082P02AtanP5 q11EdgeS000G019082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9226c52468284cd8 : q11EdgeS000G019082P02AtanP6 = N3.frac (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanP6_exact : (q11EdgeS000G019082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P02AtanP6 = N3.frac (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9226c52468284cd8
  have hBridge2 : q11EdgeS000G019082P02AtanP5 = N3.frac (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87fd68feae3163d9
  have hBridge3 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4939140141 : Int) * (4939140141 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (24395105332437499881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P02AtanDown ^ 2) = (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanDown) := pow_two q11EdgeS000G019082P02AtanDown
  have hBridge10 : (q11EdgeS000G019082P02AtanDown ^ 2) = N3.frac (24395105332437499881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8639994940866763855049034406179158909479641119601677103973389551579702829733166710064288323963401 : Int) * (24395105332437499881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P02AtanP5 * (q11EdgeS000G019082P02AtanDown ^ 2)) = N3.frac (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P02AtanP5 * (q11EdgeS000G019082P02AtanDown ^ 2)) = q11EdgeS000G019082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P02AtanDown ^ 2) 5 q11EdgeS000G019082P02AtanP5 q11EdgeS000G019082P02AtanP6 q11EdgeS000G019082P02AtanP5_exact hBridge19
def q11EdgeS000G019082P02AtanSeries : QI := ⟨((353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Rat) / (385 * 2 ^ 494)), ((353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS000G019082P02AtanShifted : QI := ⟨((353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Rat) / (385 * 2 ^ 494)), ((353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS000G019082P02AtanPositive : QI := ⟨((583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539 : Rat) / (7343292236328125 * 2 ^ 494)), ((583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS000G019082P02AtanValue : QI := ⟨((853677195723 : Rat) / 549755813888), ((213419298931 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f1c9d3e537b26805 : q11EdgeS000G019082P02AtanSeries.lo = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47a79f397f409615 : q11EdgeS000G019082P02AtanSeries.hi = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanSeries_exact : atser q11EdgeS000G019082P02AtanRatio = q11EdgeS000G019082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P02AtanRatio q11EdgeS000G019082P02AtanDown q11EdgeS000G019082P02AtanUp q11EdgeS000G019082P02AtanH0 q11EdgeS000G019082P02AtanP6 q11EdgeS000G019082P02AtanSeries
    q11EdgeS000G019082P02AtanDown_exact q11EdgeS000G019082P02AtanUp_exact q11EdgeS000G019082P02AtanH0_exact q11EdgeS000G019082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02AtanDown = N3.frac (4939140141) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G019082P02AtanUp = N3.frac (19756560565) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P02AtanH0 = N3.frac (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1a030490d7ca1518
  have hBridge7 : q11EdgeS000G019082P02AtanP6 = N3.frac (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9226c52468284cd8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4939140141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4939140141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4939140141 : Int) * (948008756117460029451842722628653182181326983000550055049410396224210780738054758404444502332761150768267822214553797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (4682348101359226142428638617753909968879178042384441401974302626373714303188275863491448954278508739124904589738554173166665377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanH0) = N3.frac (4682348101359226142428638617753909968879178042384441401974302626373714303188275863491448954278508739124904589738554173166665377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4939140141 : Int) * (210773586654171812380361385587071707061790386109818755597031994336243880080581826695957841852111194752037809385855281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1041040282506161883638563679639484718994282063362894650003969143687426799271592014869110779135492187595258485887384376003934621 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) = N3.frac (1041040282506161883638563679639484718994282063362894650003969143687426799271592014869110779135492187595258485887384376003934621) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1041040282506161883638563679639484718994282063362894650003969143687426799271592014869110779135492187595258485887384376003934621 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (80080021731243221818351052279960362999560158720222665384920703360571292251660924220700829164268629815019883529798798154148817 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) / (13 : Rat)) = N3.frac (80080021731243221818351052279960362999560158720222665384920703360571292251660924220700829164268629815019883529798798154148817) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((4682348101359226142428638617753909968879178042384441401974302626373714303188275863491448954278508739124904589738554173166665377 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (80080021731243221818351052279960362999560158720222665384920703360571292251660924220700829164268629815019883529798798154148817 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanH0) - ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) / (13 : Rat))) = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((4682348101359226142428638617753909968879178042384441401974302626373714303188275863491448954278508739124904589738554173166665377 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (80080021731243221818351052279960362999560158720222665384920703360571292251660924220700829164268629815019883529798798154148817 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (353788219759794076666731073561413212234762474587002007671767372045384563726711474372794554871142492865420824410680892038195271115131628774167577748817 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanH0) + ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) / (13 : Rat))) = N3.frac (353788219759794076666731073561413212234762474587002007671767372045384563726711474372794554871142492865420824410680892038195271115131628774167577748817) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19756560565 : Int) * 274877906944 - (4939140141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G019082P02AtanUp - q11EdgeS000G019082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((353788219759794076666731073561413212234762474587002007671767372045384563726711474372794554871142492865420824410680892038195271115131628774167577748817 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanH0) + ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P02AtanUp - q11EdgeS000G019082P02AtanDown)) = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P02AtanSeries.lo = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1c9d3e537b26805
  have hBridge52 : q11EdgeS000G019082P02AtanSeries.hi = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47a79f397f409615
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanH0) - ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) / (13 : Rat))) = q11EdgeS000G019082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanH0) + ((q11EdgeS000G019082P02AtanDown * q11EdgeS000G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P02AtanUp - q11EdgeS000G019082P02AtanDown)) = q11EdgeS000G019082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf389962d73d10fa : q11EdgeS000G019082P02AtanShifted.lo = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_751e65a2eb105d4e : q11EdgeS000G019082P02AtanShifted.hi = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanShifted_exact : atanS q11EdgeS000G019082P02AtanReduced = q11EdgeS000G019082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P02AtanReduced q11EdgeS000G019082P02AtanRatio q11EdgeS000G019082P02AtanIndex q11EdgeS000G019082P02AtanSeries q11EdgeS000G019082P02AtanShifted
    q11EdgeS000G019082P02AtanIndex_exact q11EdgeS000G019082P02AtanRatio_exact q11EdgeS000G019082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02AtanSeries.lo = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1c9d3e537b26805
  have hBridge5 : q11EdgeS000G019082P02AtanSeries.hi = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47a79f397f409615
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P02AtanSeries.lo) = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P02AtanSeries.hi) = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P02AtanShifted.lo = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf389962d73d10fa
  have hBridge17 : q11EdgeS000G019082P02AtanShifted.hi = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_751e65a2eb105d4e
  have hInt18 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P02AtanSeries.lo) = q11EdgeS000G019082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P02AtanSeries.hi) = q11EdgeS000G019082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_197cf7d9aa9d9c0e : q11EdgeS000G019082P02AtanPositive.lo = N3.frac (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7331c7f3ff0eaa2 : q11EdgeS000G019082P02AtanPositive.hi = N3.frac (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P02AtanPositive_exact : atanP q11EdgeS000G019082P02AtanMagnitude = q11EdgeS000G019082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P02AtanMagnitude q11EdgeS000G019082P02AtanReduced q11EdgeS000G019082P02AtanShifted q11EdgeS000G019082P02AtanPositive
    q11EdgeS000G019082P02AtanReduced_exact q11EdgeS000G019082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02AtanMagnitude = N3.frac (595704541947195517301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (595704541947195517301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585000632534695517300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P02AtanShifted.lo = N3.frac (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf389962d73d10fa
  have hBridge24 : q11EdgeS000G019082P02AtanShifted.hi = N3.frac (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_751e65a2eb105d4e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (353788219777703382833374827344548550861122906313475730799102889050720482234522426431908679701899840355007958666098080570573669739413921358296642872657 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539 : Int) * 100000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P02AtanShifted.hi) = N3.frac (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (353788219759794076666669411944680154953962344276746438192257710723169992274365085431206914976108713953770884772224405193237705804813683699588883159727 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973 : Int) * 200000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P02AtanShifted.lo) = N3.frac (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P02AtanPositive.lo = N3.frac (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_197cf7d9aa9d9c0e
  have hBridge46 : q11EdgeS000G019082P02AtanPositive.hi = N3.frac (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7331c7f3ff0eaa2
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P02AtanShifted.hi) = q11EdgeS000G019082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P02AtanShifted.lo) = q11EdgeS000G019082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P02AtanValue_exact : atanI q11EdgeS000G019082P02AtanArgument = q11EdgeS000G019082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P02AtanArgument q11EdgeS000G019082P02AtanMagnitude q11EdgeS000G019082P02AtanPositive q11EdgeS000G019082P02AtanValue
    q11EdgeS000G019082P02AtanMagnitude_exact q11EdgeS000G019082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02AtanArgument = N3.frac (595704541947195517301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (595704541947195517301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595704541947195517301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P02AtanPositive.lo = N3.frac (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_197cf7d9aa9d9c0e
  have hBridge10 : q11EdgeS000G019082P02AtanPositive.hi = N3.frac (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7331c7f3ff0eaa2
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1707354391446 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27749957810790583603199772308382273252386538312876846834466086452311413482042221338254774833533509000654990584202424382936202532281339675647665135823803233299595264 rfl
  have hInt13 : (583220148684911051288306650879795747487071843781134917457526924349085837783148432890991694100369366596622519680289092524412953231040711868879409065500522845409999539 : Int) * 1099511627776 < ((1707354391446 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 347835414649102231734898644401108047907991675726502494753276235252616123844710829832469553191292868779511687066341809934172382041633032150265371664176196766700404735 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P02AtanPositive.lo) = N3.frac (1707354391446) 1099511627776 := root129_rdn_cert (1707354391446 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1707354391448 : Int)-1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) < (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27749959876886142642909371068227671780217722395625635817743996126051218431477903781079804382267093045041101447231810600294045854188022777680153707574585180236546047 rfl
  have hInt17 : (583220148685252644196501438234799000243021837551479116129957179568901846314362850619067070402531069291464580382414904317819248577884898755085690203109512734324720973 : Int) * 1099511627776 ≤ (1707354391448 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 347835412583006672695189045641262649380160491643753705769998325578876318895275147389644523642559284735125576203312423716814538719726349048232883092425414819763453952 rfl
  have hBridge18 : (rup q11EdgeS000G019082P02AtanPositive.hi) = N3.frac (1707354391448) 1099511627776 := root129_rup_cert (1707354391448 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P02AtanValue.lo = N3.frac (853677195723) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082P02AtanValue.hi = N3.frac (213419298931) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707354391446 : Int) * 549755813888 = (853677195723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P02AtanPositive.lo) = q11EdgeS000G019082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707354391448 : Int) * 137438953472 = (213419298931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P02AtanPositive.hi) = q11EdgeS000G019082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P02 : EV := ⟨⟨((-342631918245 : Rat) / 549755813888), ((-685263836487 : Rat) / 1099511627776)⟩, ⟨((1418541628239 : Rat) / 2199023255552), ((1418541628241 : Rat) / 2199023255552)⟩, ⟨((853677195723 : Rat) / 549755813888), ((213419298931 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G019082P02AtU_exact : edge q11EdgeS000G019082P02U q11EdgeS000G019082Y = q11EdgeS000G019082P02 := by
  refine q11Edge082_exact q11EdgeS000G019082P02U q11EdgeS000G019082Y q11EdgeS000G019082P02LogArgument q11EdgeS000G019082P02AtanArgument q11EdgeS000G019082P02LogValue q11EdgeS000G019082P02AtanValue q11EdgeS000G019082P02
    q11EdgeS000G019082P02LogArgument_exact q11EdgeS000G019082P02AtanArgument_exact q11EdgeS000G019082P02LogValue_exact q11EdgeS000G019082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P02U = N3.frac (595704541947195517301) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (595704541947195517301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595704541947195517301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P02LogValue.lo = N3.frac (1418541628239) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082P02LogValue.hi = N3.frac (1418541628241) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418541628239 : Int) * (2199023255552 : Int) = (1418541628239 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) = N3.frac (1418541628239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418541628241 : Int) * (2199023255552 : Int) = (1418541628241 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) = N3.frac (1418541628241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P02AtanValue.lo = N3.frac (853677195723) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082P02AtanValue.hi = N3.frac (213419298931) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418541628239 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780481627313 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780481627313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595704541947195517301 : Int) * (-780481627313 : Int) * (687348509770441661440317194240000 : Int) = (-464936450296692427059663325642213 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) - (1 : Rat))) = N3.frac (-464936450296692427059663325642213) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (853677195723 : Int) * (1073982046516315096000495616 : Int) = (57110521065850152767109375 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.lo) = N3.frac (57110521065850152767109375) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-464936450296692427059663325642213 : Int) * 1073982046516315096000495616 + (57110521065850152767109375 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (-428385716814548329288713325642213 : Int) * 687348509770441661440317194240000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.lo)) = N3.frac (-428385716814548329288713325642213) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418541628241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780481627311 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780481627311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595704541947195517301 : Int) * (-780481627311 : Int) * (687348509770441661440317194240000 : Int) = (-464936450295501017975768934607611 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) - (1 : Rat))) = N3.frac (-464936450295501017975768934607611) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268495511629078774000123904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (213419298931 : Int) * (268495511629078774000123904 : Int) = (14277630266479263050234375 : Int) * 62513982790773449 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.hi) = N3.frac (14277630266479263050234375) (268495511629078774000123904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268495511629078774000123904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-464936450295501017975768934607611 : Int) * 268495511629078774000123904 + (14277630266479263050234375 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (-428385716813314104567168934607611 : Int) * 687348509770441661440317194240000 * 268495511629078774000123904 := rfl
  have hBridge77 : ((q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.hi)) = N3.frac (-428385716813314104567168934607611) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-685263836490 : Int) * 687348509770441661440317194240000 ≤ (-428385716814548329288713325642213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224495065867014745922953608691712 rfl
  have hInt80 : (-428385716814548329288713325642213 : Int) * 1099511627776 < ((-685263836490 : Int)+1) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462853443903426915517363585548287 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.lo))) = N3.frac (-685263836490) 1099511627776 := root129_rdn_cert (-685263836490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-685263836487 : Int)-1) * 687348509770441661440317194240000 < (-428385716813314104567168934607611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206842478952785146140224980516863 rfl
  have hInt84 : (-428385716813314104567168934607611 : Int) * 1099511627776 ≤ (-685263836487 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480506030817656515300092213723136 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.hi))) = N3.frac (-685263836487) 1099511627776 := root129_rup_cert (-685263836487 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P02.g.lo = N3.frac (-342631918245) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-685263836490 : Int) * 549755813888 = (-342631918245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.lo))) = q11EdgeS000G019082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P02.g.hi = N3.frac (-685263836487) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-685263836487 : Int) * 1099511627776 = (-685263836487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P02AtanValue.hi))) = q11EdgeS000G019082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P02.l.lo = N3.frac (1418541628239) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418541628239 : Int) * 2199023255552 = (1418541628239 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.lo) = q11EdgeS000G019082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P02.l.hi = N3.frac (1418541628241) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418541628241 : Int) * 2199023255552 = (1418541628241 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P02LogValue.hi) = q11EdgeS000G019082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P02.a.lo = N3.frac (853677195723) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853677195723 : Int) * 549755813888 = (853677195723 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082P02AtanValue.lo = q11EdgeS000G019082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P02.a.hi = N3.frac (213419298931) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213419298931 : Int) * 137438953472 = (213419298931 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G019082P02AtanValue.hi = q11EdgeS000G019082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P02_exact : edge (q11EdgeS000G019082X - pinnedEdge 2) q11EdgeS000G019082Y = q11EdgeS000G019082P02 := by
  rw [q11EdgeS000G019082P02U_exact]
  exact q11EdgeS000G019082P02AtU_exact

end Li2Lean.P0.Q11Data
end
