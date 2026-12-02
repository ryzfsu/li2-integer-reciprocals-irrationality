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
def q11EdgeS000G019082P07U : Rat := ((50043543215753561147 : Rat) / 39071239244233405625)
def q11EdgeS000G019082P07LogArgument : Rat := ((2506146431285603746112463195862267955609 : Rat) / 1526561736080124585566595173185781640625)
def q11EdgeS000G019082P07AtanArgument : Rat := ((50043543215753561147 : Rat) / 1337988676562500000)
theorem q11EdgeS000G019082P07U_exact : q11EdgeS000G019082X - pinnedEdge 7 = q11EdgeS000G019082P07U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (36 : Int) * 312569913953867245000) * (39071239244233405625 : Int) = (50043543215753561147 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 7) = N3.frac (50043543215753561147) (39071239244233405625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P07U = N3.frac (50043543215753561147) (39071239244233405625) := rfl
  have hInt9 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50043543215753561147 : Int) * 39071239244233405625 = (50043543215753561147 : Int) * 39071239244233405625 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 7) = q11EdgeS000G019082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P07LogArgument_exact : q11EdgeS000G019082P07U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P07LogArgument := by
  have hBridge1 : q11EdgeS000G019082P07U = N3.frac (50043543215753561147) (39071239244233405625) := rfl
  have hInt2 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50043543215753561147 : Int) * (50043543215753561147 : Int) * (1526561736080124585566595173185781640625 : Int) = (2504356217586994275875646789612267955609 : Int) * 39071239244233405625 * 39071239244233405625 := rfl
  have hBridge6 : (q11EdgeS000G019082P07U * q11EdgeS000G019082P07U) = N3.frac (2504356217586994275875646789612267955609) (1526561736080124585566595173185781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07U ^ 2) = (q11EdgeS000G019082P07U * q11EdgeS000G019082P07U) := pow_two q11EdgeS000G019082P07U
  have hBridge8 : (q11EdgeS000G019082P07U ^ 2) = N3.frac (2504356217586994275875646789612267955609) (1526561736080124585566595173185781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt10 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2140781882500000 : Int) * (2140781882500000 : Int) * (3907998044365118939050483643355601 : Int) = (4582947068440243806250000000000 : Int) * 62513982790773449 * 62513982790773449 := rfl
  have hBridge14 : (q11EdgeS000G019082Y * q11EdgeS000G019082Y) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G019082Y ^ 2) = (q11EdgeS000G019082Y * q11EdgeS000G019082Y) := pow_two q11EdgeS000G019082Y
  have hBridge16 : (q11EdgeS000G019082Y ^ 2) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := hBridge15.trans hBridge14
  have hInt17 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2504356217586994275875646789612267955609 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 1526561736080124585566595173185781640625) * (1526561736080124585566595173185781640625 : Int) = (2506146431285603746112463195862267955609 : Int) * 1526561736080124585566595173185781640625 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P07U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P07LogArgument = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := rfl
  have hInt23 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2506146431285603746112463195862267955609 : Int) * 1526561736080124585566595173185781640625 = (2506146431285603746112463195862267955609 : Int) * 1526561736080124585566595173185781640625 := rfl
  have hBridge26 : ((q11EdgeS000G019082P07U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P07AtanArgument_exact : q11EdgeS000G019082P07U / q11EdgeS000G019082Y = q11EdgeS000G019082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P07U = N3.frac (50043543215753561147) (39071239244233405625) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1337988676562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50043543215753561147 : Int) * 62513982790773449 * (1337988676562500000 : Int) = (50043543215753561147 : Int) * 39071239244233405625 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P07U / q11EdgeS000G019082Y) = N3.frac (50043543215753561147) (1337988676562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P07AtanArgument = N3.frac (50043543215753561147) (1337988676562500000) := rfl
  have hInt10 : (1337988676562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1337988676562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50043543215753561147 : Int) * 1337988676562500000 = (50043543215753561147 : Int) * 1337988676562500000 := rfl
  have hBridge13 : (q11EdgeS000G019082P07U / q11EdgeS000G019082Y) = q11EdgeS000G019082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P07LogK : Int := 1
def q11EdgeS000G019082P07LogDown : Rat := ((451265264447 : Rat) / 549755813888)
def q11EdgeS000G019082P07LogUp : Rat := ((902530528895 : Rat) / 1099511627776)
def q11EdgeS000G019082P07LogY : Rat := ((-98490549441 : Rat) / 1001021078335)
theorem q11EdgeS000G019082P07LogK_exact : logRed q11EdgeS000G019082P07LogArgument = q11EdgeS000G019082P07LogK := by
  have hBridge1 : q11EdgeS000G019082P07LogArgument = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := rfl
  have hInt2 : (1526561736080124585566595173185781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (624871261678204547944219827430232096914 : Int) * 2506146431285603746112463195862267955609 + (-1025847068909874340149569496712373016721 : Int) * 1526561736080124585566595173185781640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P07LogArgument.num = (2506146431285603746112463195862267955609 : Int) ∧ q11EdgeS000G019082P07LogArgument.den = (1526561736080124585566595173185781640625 : Nat) := N3.canonical hInt2 (624871261678204547944219827430232096914) (-1025847068909874340149569496712373016721) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2506146431285603746112463195862267955609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2506146431285603746112463195862267955609 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2506146431285603746112463195862267955609 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1526561736080124585566595173185781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1526561736080124585566595173185781640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1526561736080124585566595173185781640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2506146431285603746112463195862267955609 : Int) * 1 * (1526561736080124585566595173185781640625 : Int) = (2506146431285603746112463195862267955609 : Int) * 1526561736080124585566595173185781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P07LogArgument / pow2z (0 : Int)) = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1526561736080124585566595173185781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526561736080124585566595173185781640624 rfl
  have hInt41 : (4 : Int) * 1526561736080124585566595173185781640625 < (2506146431285603746112463195862267955609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412192349536312896071008894843677304326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2506146431285603746112463195862267955609 : Int) - (Nat.log2 1526561736080124585566595173185781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G019082P07LogDown_exact : rdn (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK) = q11EdgeS000G019082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogArgument = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := rfl
  have hInt10 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3053123472160249171133190346371563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506146431285603746112463195862267955609 : Int) * 1 * (3053123472160249171133190346371563281250 : Int) = (2506146431285603746112463195862267955609 : Int) * 1526561736080124585566595173185781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK) = N3.frac (2506146431285603746112463195862267955609) (3053123472160249171133190346371563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3053123472160249171133190346371563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902530528894 : Int) * 3053123472160249171133190346371563281250 ≤ (2506146431285603746112463195862267955609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372138097374439815111285702582725958084 rfl
  have hInt18 : (2506146431285603746112463195862267955609 : Int) * 1099511627776 < ((902530528894 : Int)+1) * 3053123472160249171133190346371563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2680985374785809356021904643788837323165 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK)) = N3.frac (902530528894) 1099511627776 := root129_rdn_cert (902530528894 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P07LogDown = N3.frac (451265264447) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902530528894 : Int) * 549755813888 = (451265264447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK)) = q11EdgeS000G019082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P07LogUp_exact : rup (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK) = q11EdgeS000G019082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogArgument = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := rfl
  have hInt10 : (1526561736080124585566595173185781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3053123472160249171133190346371563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506146431285603746112463195862267955609 : Int) * 1 * (3053123472160249171133190346371563281250 : Int) = (2506146431285603746112463195862267955609 : Int) * 1526561736080124585566595173185781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK) = N3.frac (2506146431285603746112463195862267955609) (3053123472160249171133190346371563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3053123472160249171133190346371563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902530528895 : Int)-1) * 3053123472160249171133190346371563281250 < (2506146431285603746112463195862267955609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372138097374439815111285702582725958083 rfl
  have hInt18 : (2506146431285603746112463195862267955609 : Int) * 1099511627776 ≤ (902530528895 : Int) * 3053123472160249171133190346371563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2680985374785809356021904643788837323166 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK)) = N3.frac (902530528895) 1099511627776 := root129_rup_cert (902530528895 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P07LogUp = N3.frac (902530528895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902530528895 : Int) * 1099511627776 = (902530528895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P07LogArgument / pow2z q11EdgeS000G019082P07LogK)) = q11EdgeS000G019082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P07LogY_exact : logCoordinate q11EdgeS000G019082P07LogDown = q11EdgeS000G019082P07LogY := by
  have hBridge1 : q11EdgeS000G019082P07LogDown = N3.frac (451265264447) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451265264447 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98490549441 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P07LogDown - (1 : Rat)) = N3.frac (-98490549441) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451265264447 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001021078335 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P07LogDown + (1 : Rat)) = N3.frac (1001021078335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98490549441 : Int) * 549755813888 * (1001021078335 : Int) = (-98490549441 : Int) * 549755813888 * (1001021078335 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P07LogDown - (1 : Rat)) / (q11EdgeS000G019082P07LogDown + (1 : Rat))) = N3.frac (-98490549441) (1001021078335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P07LogDown = ((q11EdgeS000G019082P07LogDown - (1 : Rat)) / (q11EdgeS000G019082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P07LogDown = N3.frac (-98490549441) (1001021078335) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt23 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98490549441 : Int) * 1001021078335 = (-98490549441 : Int) * 1001021078335 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P07LogDown = q11EdgeS000G019082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P07LogH0 : Rat := ((78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732 : Rat) / 77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125)
def q11EdgeS000G019082P07LogH1 : Rat := ((78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141 : Rat) / 232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375)
def q11EdgeS000G019082P07LogH2 : Rat := ((15602542651420727907700052725432238728896855172593104447982567768160882912 : Rat) / 77472944035590963920157311742295188009579140904005032606350913846834578125)
def q11EdgeS000G019082P07LogH3 : Rat := ((11128816768879678169324121219692874722275793206327 : Rat) / 77314974136799883297787799401830502571034361698125)
def q11EdgeS000G019082P07LogH4 : Rat := ((11109778686943338858806804 : Rat) / 99202276727825654430850275)
def q11EdgeS000G019082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P07LogP1 : Rat := ((9700388329190065412481 : Rat) / 1002043199270966206372225)
def q11EdgeS000G019082P07LogP2 : Rat := ((94097533737086828858990651529519572670575361 : Rat) / 1004090573205193289581659732491305228195251450625)
def q11EdgeS000G019082P07LogP3 : Rat := ((912782618068805515686557524351453974478997664686757529720060480641 : Rat) / 1006142130332350180781263788860976467656871959792273150731830049958890625)
def q11EdgeS000G019082P07LogP4 : Rat := ((8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321 : Rat) / 1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625)
def q11EdgeS000G019082P07LogP5 : Rat := ((85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401 : Rat) / 1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625)
def q11EdgeS000G019082P07LogP6 : Rat := ((833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881 : Rat) / 1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625)
theorem q11EdgeS000G019082P07LogH6_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 6 0 = q11EdgeS000G019082P07LogH6 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P07LogH5_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 5 1 = q11EdgeS000G019082P07LogH5 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9700388329190065412481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002043199270966206372225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH6)) = q11EdgeS000G019082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 5 0 q11EdgeS000G019082P07LogH6 q11EdgeS000G019082P07LogH5 q11EdgeS000G019082P07LogH6_exact hBridge32
theorem q11EdgeS000G019082P07LogH4_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 4 2 = q11EdgeS000G019082P07LogH4 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH4 = N3.frac (11109778686943338858806804) (99202276727825654430850275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11022475191980628270094475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9700388329190065412481 : Int) * (1 : Int) * (11022475191980628270094475 : Int) = (9700388329190065412481 : Int) * 1002043199270966206372225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH5) = N3.frac (9700388329190065412481) (11022475191980628270094475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11022475191980628270094475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99202276727825654430850275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11022475191980628270094475 + (9700388329190065412481 : Int) * 9) * (99202276727825654430850275 : Int) = (11109778686943338858806804 : Int) * 9 * 11022475191980628270094475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH5)) = N3.frac (11109778686943338858806804) (99202276727825654430850275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99202276727825654430850275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99202276727825654430850275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11109778686943338858806804 : Int) * 99202276727825654430850275 = (11109778686943338858806804 : Int) * 99202276727825654430850275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH5)) = q11EdgeS000G019082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 4 1 q11EdgeS000G019082P07LogH5 q11EdgeS000G019082P07LogH4 q11EdgeS000G019082P07LogH5_exact hBridge32
theorem q11EdgeS000G019082P07LogH3_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 3 3 = q11EdgeS000G019082P07LogH3 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH3 = N3.frac (11128816768879678169324121219692874722275793206327) (77314974136799883297787799401830502571034361698125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P07LogH4 = N3.frac (11109778686943338858806804) (99202276727825654430850275) := rfl
  have hInt19 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99202276727825654430850275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11044996305257126185398257057404357510147765956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9700388329190065412481 : Int) * (11109778686943338858806804 : Int) * (11044996305257126185398257057404357510147765956875 : Int) = (11974351946078854846552023184073887446861035636 : Int) * 1002043199270966206372225 * 99202276727825654430850275 := rfl
  have hBridge23 : ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH4) = N3.frac (11974351946078854846552023184073887446861035636) (11044996305257126185398257057404357510147765956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11044996305257126185398257057404357510147765956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77314974136799883297787799401830502571034361698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11044996305257126185398257057404357510147765956875 + (11974351946078854846552023184073887446861035636 : Int) * 7) * (77314974136799883297787799401830502571034361698125 : Int) = (11128816768879678169324121219692874722275793206327 : Int) * 7 * 11044996305257126185398257057404357510147765956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH4)) = N3.frac (11128816768879678169324121219692874722275793206327) (77314974136799883297787799401830502571034361698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77314974136799883297787799401830502571034361698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77314974136799883297787799401830502571034361698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11128816768879678169324121219692874722275793206327 : Int) * 77314974136799883297787799401830502571034361698125 = (11128816768879678169324121219692874722275793206327 : Int) * 77314974136799883297787799401830502571034361698125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH4)) = q11EdgeS000G019082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 3 2 q11EdgeS000G019082P07LogH4 q11EdgeS000G019082P07LogH3 q11EdgeS000G019082P07LogH4_exact hBridge32
theorem q11EdgeS000G019082P07LogH2_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 2 4 = q11EdgeS000G019082P07LogH2 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH2 = N3.frac (15602542651420727907700052725432238728896855172593104447982567768160882912) (77472944035590963920157311742295188009579140904005032606350913846834578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P07LogH3 = N3.frac (11128816768879678169324121219692874722275793206327) (77314974136799883297787799401830502571034361698125) := rfl
  have hInt19 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77314974136799883297787799401830502571034361698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9700388329190065412481 : Int) * (11128816768879678169324121219692874722275793206327 : Int) * (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) = (107953844302535123668590376973201126981026991792097926712384998793967287 : Int) * 1002043199270966206372225 * 77314974136799883297787799401830502571034361698125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH3) = N3.frac (107953844302535123668590376973201126981026991792097926712384998793967287) (77472944035590963920157311742295188009579140904005032606350913846834578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77472944035590963920157311742295188009579140904005032606350913846834578125 + (107953844302535123668590376973201126981026991792097926712384998793967287 : Int) * 5) * (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) = (15602542651420727907700052725432238728896855172593104447982567768160882912 : Int) * 5 * 77472944035590963920157311742295188009579140904005032606350913846834578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH3)) = N3.frac (15602542651420727907700052725432238728896855172593104447982567768160882912) (77472944035590963920157311742295188009579140904005032606350913846834578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15602542651420727907700052725432238728896855172593104447982567768160882912 : Int) * 77472944035590963920157311742295188009579140904005032606350913846834578125 = (15602542651420727907700052725432238728896855172593104447982567768160882912 : Int) * 77472944035590963920157311742295188009579140904005032606350913846834578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH3)) = q11EdgeS000G019082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 2 3 q11EdgeS000G019082P07LogH3 q11EdgeS000G019082P07LogH2 q11EdgeS000G019082P07LogH3_exact hBridge32
theorem q11EdgeS000G019082P07LogH1_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 1 5 = q11EdgeS000G019082P07LogH1 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH1 = N3.frac (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141) (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P07LogH2 = N3.frac (15602542651420727907700052725432238728896855172593104447982567768160882912) (77472944035590963920157311742295188009579140904005032606350913846834578125) := rfl
  have hInt19 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77472944035590963920157311742295188009579140904005032606350913846834578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77631236698364089083859792296465494026574657185409132609330427040897988579799021525779844592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9700388329190065412481 : Int) * (15602542651420727907700052725432238728896855172593104447982567768160882912 : Int) * (77631236698364089083859792296465494026574657185409132609330427040897988579799021525779844592578125 : Int) = (151350722641531847969332856740917808663417575654048474965570714817001528945053367837438424424672 : Int) * 1002043199270966206372225 * 77472944035590963920157311742295188009579140904005032606350913846834578125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH2) = N3.frac (151350722641531847969332856740917808663417575654048474965570714817001528945053367837438424424672) (77631236698364089083859792296465494026574657185409132609330427040897988579799021525779844592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77631236698364089083859792296465494026574657185409132609330427040897988579799021525779844592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77631236698364089083859792296465494026574657185409132609330427040897988579799021525779844592578125 + (151350722641531847969332856740917808663417575654048474965570714817001528945053367837438424424672 : Int) * 3) * (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 : Int) = (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141 : Int) * 3 * 77631236698364089083859792296465494026574657185409132609330427040897988579799021525779844592578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH2)) = N3.frac (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141) (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141 : Int) * 232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 = (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141 : Int) * 232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH2)) = q11EdgeS000G019082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 1 4 q11EdgeS000G019082P07LogH2 q11EdgeS000G019082P07LogH1 q11EdgeS000G019082P07LogH2_exact hBridge32
theorem q11EdgeS000G019082P07LogH0_exact : hsum (q11EdgeS000G019082P07LogY ^ 2) 0 6 = q11EdgeS000G019082P07LogH0 := by
  have hBridge1 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt2 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge6 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge8 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P07LogH0 = N3.frac (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732) (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P07LogH1 = N3.frac (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141) (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375) := rfl
  have hInt19 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9700388329190065412481 : Int) * (78085288866288684627767790866688247452564909912371278034227139185348993166634181629292159865852141 : Int) * (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) = (252485874933327236848343194514911693195895959821136501747317485337670152383608974129135416063906533731008323268573990607 : Int) * 1002043199270966206372225 * 232893710095092267251579376889396482079723971556227397827991281122693965739397064577339533777734375 := rfl
  have hBridge23 : ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH1) = N3.frac (252485874933327236848343194514911693195895959821136501747317485337670152383608974129135416063906533731008323268573990607) (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 + (252485874933327236848343194514911693195895959821136501747317485337670152383608974129135416063906533731008323268573990607 : Int) * 1) * (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) = (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732 : Int) * 1 * 77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH1)) = N3.frac (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732) (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732 : Int) * 77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 = (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732 : Int) * 77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P07LogY ^ 2) * q11EdgeS000G019082P07LogH1)) = q11EdgeS000G019082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 0 5 q11EdgeS000G019082P07LogH1 q11EdgeS000G019082P07LogH0 q11EdgeS000G019082P07LogH1_exact hBridge32
theorem q11EdgeS000G019082P07LogP0_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P07LogP0 := by
  have hBridge1 : q11EdgeS000G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P07LogP1_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P07LogP1 := by
  have hBridge1 : q11EdgeS000G019082P07LogP1 = N3.frac (9700388329190065412481) (1002043199270966206372225) := rfl
  have hBridge2 : q11EdgeS000G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt4 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge8 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge10 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9700388329190065412481 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1 * 1002043199270966206372225 := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogP0 * (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9700388329190065412481 : Int) * 1002043199270966206372225 = (9700388329190065412481 : Int) * 1002043199270966206372225 := rfl
  have hBridge19 : (q11EdgeS000G019082P07LogP0 * (q11EdgeS000G019082P07LogY ^ 2)) = q11EdgeS000G019082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 0 q11EdgeS000G019082P07LogP0 q11EdgeS000G019082P07LogP1 q11EdgeS000G019082P07LogP0_exact hBridge19
theorem q11EdgeS000G019082P07LogP2_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P07LogP2 := by
  have hBridge1 : q11EdgeS000G019082P07LogP2 = N3.frac (94097533737086828858990651529519572670575361) (1004090573205193289581659732491305228195251450625) := rfl
  have hBridge2 : q11EdgeS000G019082P07LogP1 = N3.frac (9700388329190065412481) (1002043199270966206372225) := rfl
  have hBridge3 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt4 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge8 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge10 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge9.trans hBridge8
  have hInt11 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004090573205193289581659732491305228195251450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9700388329190065412481 : Int) * (9700388329190065412481 : Int) * (1004090573205193289581659732491305228195251450625 : Int) = (94097533737086828858990651529519572670575361 : Int) * 1002043199270966206372225 * 1002043199270966206372225 := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogP1 * (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (94097533737086828858990651529519572670575361) (1004090573205193289581659732491305228195251450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004090573205193289581659732491305228195251450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004090573205193289581659732491305228195251450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94097533737086828858990651529519572670575361 : Int) * 1004090573205193289581659732491305228195251450625 = (94097533737086828858990651529519572670575361 : Int) * 1004090573205193289581659732491305228195251450625 := rfl
  have hBridge19 : (q11EdgeS000G019082P07LogP1 * (q11EdgeS000G019082P07LogY ^ 2)) = q11EdgeS000G019082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 1 q11EdgeS000G019082P07LogP1 q11EdgeS000G019082P07LogP2 q11EdgeS000G019082P07LogP1_exact hBridge19
theorem q11EdgeS000G019082P07LogP3_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P07LogP3 := by
  have hBridge1 : q11EdgeS000G019082P07LogP3 = N3.frac (912782618068805515686557524351453974478997664686757529720060480641) (1006142130332350180781263788860976467656871959792273150731830049958890625) := rfl
  have hBridge2 : q11EdgeS000G019082P07LogP2 = N3.frac (94097533737086828858990651529519572670575361) (1004090573205193289581659732491305228195251450625) := rfl
  have hBridge3 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt4 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge8 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge10 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge9.trans hBridge8
  have hInt11 : (1004090573205193289581659732491305228195251450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006142130332350180781263788860976467656871959792273150731830049958890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94097533737086828858990651529519572670575361 : Int) * (9700388329190065412481 : Int) * (1006142130332350180781263788860976467656871959792273150731830049958890625 : Int) = (912782618068805515686557524351453974478997664686757529720060480641 : Int) * 1004090573205193289581659732491305228195251450625 * 1002043199270966206372225 := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogP2 * (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (912782618068805515686557524351453974478997664686757529720060480641) (1006142130332350180781263788860976467656871959792273150731830049958890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006142130332350180781263788860976467656871959792273150731830049958890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006142130332350180781263788860976467656871959792273150731830049958890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912782618068805515686557524351453974478997664686757529720060480641 : Int) * 1006142130332350180781263788860976467656871959792273150731830049958890625 = (912782618068805515686557524351453974478997664686757529720060480641 : Int) * 1006142130332350180781263788860976467656871959792273150731830049958890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P07LogP2 * (q11EdgeS000G019082P07LogY ^ 2)) = q11EdgeS000G019082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 2 q11EdgeS000G019082P07LogP2 q11EdgeS000G019082P07LogP3 q11EdgeS000G019082P07LogP2_exact hBridge19
theorem q11EdgeS000G019082P07LogP4_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P07LogP4 := by
  have hBridge1 : q11EdgeS000G019082P07LogP4 = N3.frac (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321) (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625) := rfl
  have hBridge2 : q11EdgeS000G019082P07LogP3 = N3.frac (912782618068805515686557524351453974478997664686757529720060480641) (1006142130332350180781263788860976467656871959792273150731830049958890625) := rfl
  have hBridge3 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt4 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge8 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge10 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge9.trans hBridge8
  have hInt11 : (1006142130332350180781263788860976467656871959792273150731830049958890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (912782618068805515686557524351453974478997664686757529720060480641 : Int) * (9700388329190065412481 : Int) * (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 : Int) = (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321 : Int) * 1006142130332350180781263788860976467656871959792273150731830049958890625 * 1002043199270966206372225 := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogP3 * (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321) (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321 : Int) * 1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 = (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321 : Int) * 1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P07LogP3 * (q11EdgeS000G019082P07LogY ^ 2)) = q11EdgeS000G019082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 3 q11EdgeS000G019082P07LogP3 q11EdgeS000G019082P07LogP4 q11EdgeS000G019082P07LogP3_exact hBridge19
theorem q11EdgeS000G019082P07LogP5_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P07LogP5 := by
  have hBridge1 : q11EdgeS000G019082P07LogP5 = N3.frac (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401) (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625) := rfl
  have hBridge2 : q11EdgeS000G019082P07LogP4 = N3.frac (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321) (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625) := rfl
  have hBridge3 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt4 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge8 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge10 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge9.trans hBridge8
  have hInt11 : (1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8854345855402193948145443635383910899989526103817115720359469621128762750602298780280321 : Int) * (9700388329190065412481 : Int) * (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 : Int) = (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401 : Int) * 1008197879199533624465711588265785636708761781628690033887408143388285565971415863971166812890625 * 1002043199270966206372225 := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogP4 * (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401) (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401 : Int) * 1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 = (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401 : Int) * 1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P07LogP4 * (q11EdgeS000G019082P07LogY ^ 2)) = q11EdgeS000G019082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 4 q11EdgeS000G019082P07LogP4 q11EdgeS000G019082P07LogP5 q11EdgeS000G019082P07LogP4_exact hBridge19
theorem q11EdgeS000G019082P07LogP6_exact : (q11EdgeS000G019082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P07LogP6 := by
  have hBridge1 : q11EdgeS000G019082P07LogP6 = N3.frac (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881) (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625) := rfl
  have hBridge2 : q11EdgeS000G019082P07LogP5 = N3.frac (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401) (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625) := rfl
  have hBridge3 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hInt4 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge8 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge10 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge9.trans hBridge8
  have hInt11 : (1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85890593198355868672840943410112046398174264431705852901719143725405334035286703893808575225634391399672086401 : Int) * (9700388329190065412481 : Int) * (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 : Int) = (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881 : Int) * 1010257828371303786966906704493167751185263036522651557285602355218669931302691315721558692853745746758127116146962890625 * 1002043199270966206372225 := rfl
  have hBridge15 : (q11EdgeS000G019082P07LogP5 * (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881) (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881 : Int) * 1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 = (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881 : Int) * 1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P07LogP5 * (q11EdgeS000G019082P07LogY ^ 2)) = q11EdgeS000G019082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07LogY ^ 2) 5 q11EdgeS000G019082P07LogP5 q11EdgeS000G019082P07LogP6 q11EdgeS000G019082P07LogP5_exact hBridge19
def q11EdgeS000G019082P07LogPositive : QI := ⟨((545059043011 : Rat) / 1099511627776), ((272529521507 : Rat) / 549755813888)⟩
theorem q11EdgeS000G019082P07LogPositive_exact : logPos q11EdgeS000G019082P07LogArgument q11EdgeS000G019082P07LogK = q11EdgeS000G019082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P07LogArgument q11EdgeS000G019082P07LogK q11EdgeS000G019082P07LogDown q11EdgeS000G019082P07LogUp q11EdgeS000G019082P07LogY q11EdgeS000G019082P07LogH0 q11EdgeS000G019082P07LogP6 q11EdgeS000G019082P07LogPositive
    q11EdgeS000G019082P07LogDown_exact q11EdgeS000G019082P07LogUp_exact q11EdgeS000G019082P07LogY_exact q11EdgeS000G019082P07LogH0_exact q11EdgeS000G019082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07LogDown = N3.frac (451265264447) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G019082P07LogUp = N3.frac (902530528895) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P07LogY = N3.frac (-98490549441) (1001021078335) := rfl
  have hBridge7 : q11EdgeS000G019082P07LogH0 = N3.frac (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732) (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125) := rfl
  have hBridge8 : q11EdgeS000G019082P07LogP6 = N3.frac (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881) (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451265264447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451265264446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001021078335 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001021078334 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98490549441 : Int) * 1 < (0 : Int) * 1001021078335 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98490549440 rfl
  have hBridge16 : q11EdgeS000G019082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082P07LogY) = N3.frac (98490549441) (1001021078335) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98490549441) (1001021078335))
  have hInt18 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98490549441 : Int) * (78042338659523718833300159440488828534461149772065306412738698837175254862690840284689154765802329034106796266584716568732 : Int) * (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) = (-7686432814237086495263332190566647863981517443919303941924655170036818647835627871357011712777755063766645192968176243427670920678812 : Int) * 1001021078335 * 77789852784590391596451816245973916841265253812244169910991381351837584710307231310560019349738422500375787943316142578125 := rfl
  have hBridge22 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0) = N3.frac (-7686432814237086495263332190566647863981517443919303941924655170036818647835627871357011712777755063766645192968176243427670920678812) (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7686432814237086495263332190566647863981517443919303941924655170036818647835627871357011712777755063766645192968176243427670920678812 : Int) * (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) = (-15372865628474172990526664381133295727963034887838607883849310340073637295671255742714023425555510127533290385936352486855341841357624 : Int) * 1 * 77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) = N3.frac (-15372865628474172990526664381133295727963034887838607883849310340073637295671255742714023425555510127533290385936352486855341841357624) (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1013355646478107488733256135981224670367914794928257711019485791370583510413515104804734045763183532526294420117389476672873057782563925705606562972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98490549441 : Int) * (833172107848542881487166287959130935414504246446575274983358105816022642876424904432713914063534027626712199597618087958947935770881 : Int) * (1013355646478107488733256135981224670367914794928257711019485791370583510413515104804734045763183532526294420117389476672873057782563925705606562972412109375 : Int) = (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * 1001021078335 * 1012321986429719937704748267898244996417550681313803696728313599972565667016559671637789984442789013617513557047719263971269848078252480712890625 := rfl
  have hBridge32 : ((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) = N3.frac (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521) (1013355646478107488733256135981224670367914794928257711019485791370583510413515104804734045763183532526294420117389476672873057782563925705606562972412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001021078335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98490549441 : Int) * (-98490549441 : Int) * (1002043199270966206372225 : Int) = (9700388329190065412481 : Int) * 1001021078335 * 1001021078335 := rfl
  have hBridge37 : (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) = N3.frac (9700388329190065412481) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082P07LogY ^ 2) = (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogY) := pow_two q11EdgeS000G019082P07LogY
  have hBridge39 : (q11EdgeS000G019082P07LogY ^ 2) = N3.frac (9700388329190065412481) (1002043199270966206372225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002043199270966206372225 - (9700388329190065412481 : Int) * 1) * (1002043199270966206372225 : Int) = (992342810941776140959744 : Int) * 1 * 1002043199270966206372225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2)) = N3.frac (992342810941776140959744) (1002043199270966206372225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1013355646478107488733256135981224670367914794928257711019485791370583510413515104804734045763183532526294420117389476672873057782563925705606562972412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002043199270966206372225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1003545746771620945942704521527162722149226983228949917837708345629577709187172795955321408193791537165754368232664505773610539695145661562775142400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992342810941776140959744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * 1002043199270966206372225 * (1003545746771620945942704521527162722149226983228949917837708345629577709187172795955321408193791537165754368232664505773610539695145661562775142400000000000 : Int) = (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * 1013355646478107488733256135981224670367914794928257711019485791370583510413515104804734045763183532526294420117389476672873057782563925705606562972412109375 * (992342810941776140959744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))) = N3.frac (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521) (1003545746771620945942704521527162722149226983228949917837708345629577709187172795955321408193791537165754368232664505773610539695145661562775142400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1003545746771620945942704521527162722149226983228949917837708345629577709187172795955321408193791537165754368232664505773610539695145661562775142400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * (501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 : Int) = (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * 1 * 1003545746771620945942704521527162722149226983228949917837708345629577709187172795955321408193791537165754368232664505773610539695145661562775142400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2)))) = N3.frac (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521) (501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G019082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G019082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G019082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902530528895 : Int) * 549755813888 - (451265264447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G019082P07LogUp - q11EdgeS000G019082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902530528894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451265264447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902530528894 : Int) = (1 : Int) * 1099511627776 * (451265264447 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082P07LogUp - q11EdgeS000G019082P07LogDown) / q11EdgeS000G019082P07LogDown) = N3.frac (1) (902530528894) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7727302250141481283758824815759152960549047770862914367350354261347748360741230528855974843092194836176308635391516694456801155652621594033368596480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15372865628474172990526664381133295727963034887838607883849310340073637295671255742714023425555510127533290385936352486855341841357624 : Int) * 501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 - (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * 77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875) * (7727302250141481283758824815759152960549047770862914367350354261347748360741230528855974843092194836176308635391516694456801155652621594033368596480000000000 : Int) = (-1525515269000291208003929133125407463246030966586251236891953550473530255622477919856918011362385701017529313329954776286123561322160739782295226501040012649 : Int) * 77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 * 501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) = N3.frac (-1525515269000291208003929133125407463246030966586251236891953550473530255622477919856918011362385701017529313329954776286123561322160739782295226501040012649) (7727302250141481283758824815759152960549047770862914367350354261347748360741230528855974843092194836176308635391516694456801155652621594033368596480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7727302250141481283758824815759152960549047770862914367350354261347748360741230528855974843092194836176308635391516694456801155652621594033368596480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1525515269000291208003929133125407463246030966586251236891953550473530255622477919856918011362385701017529313329954776286123561322160739782295226501040012649 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7727302250141481283758824815759152960549047770862914367350354261347748360741230528855974843092194836176308635391516694456801155652621594033368596480000000000) * (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 : Int) = (187043090772451064173360945190093677188073714341656844320262562514502609340325105968799435606811377452786526499107225605894611521178200662645967728899426441884991067 : Int) * 7727302250141481283758824815759152960549047770862914367350354261347748360741230528855974843092194836176308635391516694456801155652621594033368596480000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogK : Rat) * L2.lo)) = N3.frac (187043090772451064173360945190093677188073714341656844320262562514502609340325105968799435606811377452786526499107225605894611521178200662645967728899426441884991067) (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15372865628474172990526664381133295727963034887838607883849310340073637295671255742714023425555510127533290385936352486855341841357624 : Int) * 501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 + (82059578680919096808920354891227228381834808313150870685876601973081087758196013503353909810883123363154557786747064597956648446386847578627521 : Int) * 77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875) * (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 : Int) = (-7627576344988818864902784124718463581576905839760453623979542518282026281408535111769827870732412002976770565651848079531458758662718375050732557978091425011 : Int) * 77869282317951576267160119258414081838726961396900128590617553529707669080493653275645065842213621191507998189743616899367294482421875 * 501772873385810472971352260763581361074613491614474958918854172814788854593586397977660704096895768582877184116332252886805269847572830781387571200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) = N3.frac (-7627576344988818864902784124718463581576905839760453623979542518282026281408535111769827870732412002976770565651848079531458758662718375050732557978091425011) (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902530528894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7627576344988818864902784124718463581576905839760453623979542518282026281408535111769827870732412002976770565651848079531458758662718375050732557978091425011 : Int) * 902530528894 + (1 : Int) * 38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000) * (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 : Int) = (-7627576344946009774225204208714738465287581263207084043758980530688439469907271264967765709791041272596473068146150875672594625900153837080300148378091425011 : Int) * 38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 * 902530528894 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogUp - q11EdgeS000G019082P07LogDown) / q11EdgeS000G019082P07LogDown)) = N3.frac (-7627576344946009774225204208714738465287581263207084043758980530688439469907271264967765709791041272596473068146150875672594625900153837080300148378091425011) (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7627576344946009774225204208714738465287581263207084043758980530688439469907271264967765709791041272596473068146150875672594625900153837080300148378091425011 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000) * (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 : Int) = (187043090772992531613137097222935535170118320726451452772445496699400327895421493719029543896114047229499938342067030097485477965393117120687569192819072400910057893 : Int) * 38636511250707406418794124078795764802745238854314571836751771306738741803706152644279874215460974180881543176957583472284005778263107970166842982400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogUp - q11EdgeS000G019082P07LogDown) / q11EdgeS000G019082P07LogDown)) + ((q11EdgeS000G019082P07LogK : Rat) * L2.hi)) = N3.frac (187043090772992531613137097222935535170118320726451452772445496699400327895421493719029543896114047229499938342067030097485477965393117120687569192819072400910057893) (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545059043011 : Int) * 377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 ≤ (187043090772451064173360945190093677188073714341656844320262562514502609340325105968799435606811377452786526499107225605894611521178200662645967728899426441884991067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308575651811740079519141748107874208566965469671074166809626503890673612358078264794441787193324584310896248982965534692925111217217961433439908109742393860389076992 rfl
  have hInt115 : (187043090772451064173360945190093677188073714341656844320262562514502609340325105968799435606811377452786526499107225605894611521178200662645967728899426441884991067 : Int) * 1099511627776 < ((545059043011 : Int)+1) * 377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68734028370949436289394619849115682084843503515591573783652512776696913068739632122353859442036491674275071104510866403598382711132702337720667890257606139610923007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogK : Rat) * L2.lo))) = N3.frac (545059043011) 1099511627776 := root129_rdn_cert (545059043011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545059043014 : Int)-1) * 377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 < (187043090772992531613137097222935535170118320726451452772445496699400327895421493719029543896114047229499938342067030097485477965393117120687569192819072400910057893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149306037542341218597671693219978174050070077985968511787834755138680597337615354696779668059364347243964331095802400392838016521690264611273217783014217702826835967 rfl
  have hInt119 : (187043090772992531613137097222935535170118320726451452772445496699400327895421493719029543896114047229499938342067030097485477965393117120687569192819072400910057893 : Int) * 1099511627776 ≤ (545059043014 : Int) * 377309680182689515808536367956989890651808973186665740593279016667370525426817896916795646635361075985171320087476401096523493928350663771160576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228003642640348297210864674737011716601738895200697228805444261528689928089202542220015978575996728741206988991674000703685477406660399159887358216985782297173164032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogUp - q11EdgeS000G019082P07LogDown) / q11EdgeS000G019082P07LogDown)) + ((q11EdgeS000G019082P07LogK : Rat) * L2.hi))) = N3.frac (545059043014) 1099511627776 := root129_rup_cert (545059043014 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082P07LogPositive.lo = N3.frac (545059043011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082P07LogPositive.hi = N3.frac (272529521507) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545059043011 : Int) * 1099511627776 = (545059043011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogK : Rat) * L2.lo))) = q11EdgeS000G019082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545059043014 : Int) * 549755813888 = (272529521507 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082P07LogY * q11EdgeS000G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P07LogY) * q11EdgeS000G019082P07LogP6) / ((1 : Rat) - (q11EdgeS000G019082P07LogY ^ 2))))) + ((q11EdgeS000G019082P07LogUp - q11EdgeS000G019082P07LogDown) / q11EdgeS000G019082P07LogDown)) + ((q11EdgeS000G019082P07LogK : Rat) * L2.hi))) = q11EdgeS000G019082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082P07LogValue : QI := ⟨((545059043011 : Rat) / 1099511627776), ((272529521507 : Rat) / 549755813888)⟩
theorem q11EdgeS000G019082P07LogValue_exact : logI q11EdgeS000G019082P07LogArgument = q11EdgeS000G019082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P07LogArgument q11EdgeS000G019082P07LogK q11EdgeS000G019082P07LogPositive q11EdgeS000G019082P07LogValue q11EdgeS000G019082P07LogK_exact q11EdgeS000G019082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07LogArgument = N3.frac (2506146431285603746112463195862267955609) (1526561736080124585566595173185781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1526561736080124585566595173185781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526561736080124585566595173185781640624 rfl
  have hInt7 : (0 : Int) * 1526561736080124585566595173185781640625 < (2506146431285603746112463195862267955609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506146431285603746112463195862267955608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P07LogPositive.lo = N3.frac (545059043011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082P07LogPositive.hi = N3.frac (272529521507) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G019082P07LogValue.lo = N3.frac (545059043011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082P07LogValue.hi = N3.frac (272529521507) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545059043011 : Int) * 1099511627776 = (545059043011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082P07LogPositive.lo = q11EdgeS000G019082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272529521507 : Int) * 549755813888 = (272529521507 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G019082P07LogPositive.hi = q11EdgeS000G019082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P07AtanMagnitude : Rat := ((50043543215753561147 : Rat) / 1337988676562500000)
def q11EdgeS000G019082P07AtanReduced : Rat := ((1337988676562500000 : Rat) / 50043543215753561147)
def q11EdgeS000G019082P07AtanRatio : Rat := ((1337988676562500000 : Rat) / 50043543215753561147)
def q11EdgeS000G019082P07AtanDown : Rat := ((29397081285 : Rat) / 1099511627776)
def q11EdgeS000G019082P07AtanUp : Rat := ((14698540643 : Rat) / 549755813888)
def q11EdgeS000G019082P07AtanIndex : Nat := 0
theorem q11EdgeS000G019082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P07AtanArgument = q11EdgeS000G019082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P07AtanArgument = N3.frac (50043543215753561147) (1337988676562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1337988676562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337988676562499999 rfl
  have hInt5 : (0 : Int) * 1337988676562500000 ≤ (50043543215753561147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50043543215753561147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P07AtanMagnitude = N3.frac (50043543215753561147) (1337988676562500000) := rfl
  have hInt8 : (1337988676562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1337988676562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50043543215753561147 : Int) * 1337988676562500000 = (50043543215753561147 : Int) * 1337988676562500000 := rfl
  have hBridge11 : q11EdgeS000G019082P07AtanArgument = q11EdgeS000G019082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P07AtanMagnitude = q11EdgeS000G019082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P07AtanMagnitude = N3.frac (50043543215753561147) (1337988676562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1337988676562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337988676562499999 rfl
  have hInt5 : (1 : Int) * 1337988676562500000 < (50043543215753561147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48705554539191061146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1337988676562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1337988676562500000 * (50043543215753561147 : Int) = (1337988676562500000 : Int) * 1 * (50043543215753561147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P07AtanMagnitude) = N3.frac (1337988676562500000) (50043543215753561147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P07AtanReduced = N3.frac (1337988676562500000) (50043543215753561147) := rfl
  have hInt14 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1337988676562500000 : Int) * 50043543215753561147 = (1337988676562500000 : Int) * 50043543215753561147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P07AtanMagnitude) = q11EdgeS000G019082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P07AtanIndex_exact : atIdx q11EdgeS000G019082P07AtanReduced = q11EdgeS000G019082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P07AtanReduced = N3.frac (1337988676562500000) (50043543215753561147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50043543215753561147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50043543215753561146 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1337988676562500000 : Int) * 8 < (1 : Int) * 50043543215753561147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39339633803253561146 rfl
  have hBridge13 : q11EdgeS000G019082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P07AtanIndex]
theorem q11EdgeS000G019082P07AtanRatio_exact : (q11EdgeS000G019082P07AtanReduced - (q11EdgeS000G019082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P07AtanReduced * ((q11EdgeS000G019082P07AtanIndex : Rat) / 4)) = q11EdgeS000G019082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P07AtanReduced = N3.frac (1337988676562500000) (50043543215753561147) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1337988676562500000 : Int) * 1 - (0 : Int) * 50043543215753561147) * (50043543215753561147 : Int) = (1337988676562500000 : Int) * 50043543215753561147 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P07AtanReduced - ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1337988676562500000) (50043543215753561147) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1337988676562500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50043543215753561147 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P07AtanReduced * ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P07AtanReduced * ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1337988676562500000 : Int) * 1 * (50043543215753561147 : Int) = (1337988676562500000 : Int) * 50043543215753561147 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P07AtanReduced - ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P07AtanReduced * ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1337988676562500000) (50043543215753561147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P07AtanRatio = N3.frac (1337988676562500000) (50043543215753561147) := rfl
  have hInt35 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50043543215753561147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1337988676562500000 : Int) * 50043543215753561147 = (1337988676562500000 : Int) * 50043543215753561147 := rfl
  have hBridge38 : ((q11EdgeS000G019082P07AtanReduced - ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P07AtanReduced * ((q11EdgeS000G019082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P07AtanDown_exact : rdn q11EdgeS000G019082P07AtanRatio = q11EdgeS000G019082P07AtanDown := by
  have hBridge1 : q11EdgeS000G019082P07AtanRatio = N3.frac (1337988676562500000) (50043543215753561147) := rfl
  have hInt2 : 0 < (50043543215753561147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29397081285 : Int) * 50043543215753561147 ≤ (1337988676562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10172625633423166105 rfl
  have hInt4 : (1337988676562500000 : Int) * 1099511627776 < ((29397081285 : Int)+1) * 50043543215753561147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39870917582330395041 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P07AtanRatio) = N3.frac (29397081285) 1099511627776 := root129_rdn_cert (29397081285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29397081285 : Int) * 1099511627776 = (29397081285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P07AtanRatio) = q11EdgeS000G019082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P07AtanUp_exact : rup q11EdgeS000G019082P07AtanRatio = q11EdgeS000G019082P07AtanUp := by
  have hBridge1 : q11EdgeS000G019082P07AtanRatio = N3.frac (1337988676562500000) (50043543215753561147) := rfl
  have hInt2 : 0 < (50043543215753561147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29397081286 : Int)-1) * 50043543215753561147 < (1337988676562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10172625633423166104 rfl
  have hInt4 : (1337988676562500000 : Int) * 1099511627776 ≤ (29397081286 : Int) * 50043543215753561147 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39870917582330395042 rfl
  have hBridge5 : (rup q11EdgeS000G019082P07AtanRatio) = N3.frac (29397081286) 1099511627776 := root129_rup_cert (29397081286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P07AtanUp = N3.frac (14698540643) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29397081286 : Int) * 549755813888 = (14698540643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P07AtanRatio) = q11EdgeS000G019082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P07AtanH0 : Rat := ((18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107 : Rat) / (7 * 2 ^ 400))
def q11EdgeS000G019082P07AtanH1 : Rat := ((14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887 : Rat) / (21 * 2 ^ 320))
def q11EdgeS000G019082P07AtanH2 : Rat := ((12361617898765118044708901931017308647622656503889829452395104323389869807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS000G019082P07AtanH3 : Rat := ((1460689537293492844901693021559145487198436987301 : Rat) / (7 * 2 ^ 160))
def q11EdgeS000G019082P07AtanH4 : Rat := ((1208218756388020804227901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G019082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P07AtanP1 : Rat := ((864188388076897251225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P07AtanP2 : Rat := ((746821570086945967161440737845960764000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P07AtanP3 : Rat := ((645394528834495381099571236126445333504038759963348996682015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P07AtanP4 : Rat := ((557742457547131147408910831805796003015176710138934486601087551149771146955000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P07AtanP5 : Rat := ((481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P07AtanP6 : Rat := ((416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P07AtanH6_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 6 0 = q11EdgeS000G019082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P07AtanH5_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 5 1 = q11EdgeS000G019082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-864188388076897251225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH6)) = q11EdgeS000G019082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P07AtanDown ^ 2) 5 0 q11EdgeS000G019082P07AtanH6 q11EdgeS000G019082P07AtanH5 q11EdgeS000G019082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9878c118b7e7bfb : q11EdgeS000G019082P07AtanH4 = N3.frac (1208218756388020804227901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanH4_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 4 2 = q11EdgeS000G019082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH4 = N3.frac (1208218756388020804227901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9878c118b7e7bfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-864188388076897251225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-78562580734263386475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH5) = N3.frac (-78562580734263386475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-78562580734263386475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208218756388020804227901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH5)) = N3.frac (1208218756388020804227901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208218756388020804227901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208218756388020804227901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH5)) = q11EdgeS000G019082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P07AtanDown ^ 2) 4 1 q11EdgeS000G019082P07AtanH5 q11EdgeS000G019082P07AtanH4 q11EdgeS000G019082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ea195d5781e2566 : q11EdgeS000G019082P07AtanH3 = N3.frac (1460689537293492844901693021559145487198436987301) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanH3_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 3 3 = q11EdgeS000G019082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH3 = N3.frac (1460689537293492844901693021559145487198436987301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ea195d5781e2566
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P07AtanH4 = N3.frac (1208218756388020804227901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9878c118b7e7bfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-864188388076897251225 : Int) * (1208218756388020804227901 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-116014291058581900284544451019647493927936525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH4) = N3.frac (-116014291058581900284544451019647493927936525) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-116014291058581900284544451019647493927936525 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460689537293492844901693021559145487198436987301 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH4)) = N3.frac (1460689537293492844901693021559145487198436987301) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460689537293492844901693021559145487198436987301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460689537293492844901693021559145487198436987301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH4)) = q11EdgeS000G019082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P07AtanDown ^ 2) 3 2 q11EdgeS000G019082P07AtanH4 q11EdgeS000G019082P07AtanH3 q11EdgeS000G019082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45776d1d521e6ddb : q11EdgeS000G019082P07AtanH2 = N3.frac (12361617898765118044708901931017308647622656503889829452395104323389869807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanH2_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 2 4 = q11EdgeS000G019082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH2 = N3.frac (12361617898765118044708901931017308647622656503889829452395104323389869807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45776d1d521e6ddb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P07AtanH3 = N3.frac (1460689537293492844901693021559145487198436987301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ea195d5781e2566
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-864188388076897251225 : Int) * (1460689537293492844901693021559145487198436987301 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-1262310936714452474836114836624192633946154847900650891227817131693725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH3) = N3.frac (-1262310936714452474836114836624192633946154847900650891227817131693725) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-1262310936714452474836114836624192633946154847900650891227817131693725 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12361617898765118044708901931017308647622656503889829452395104323389869807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH3)) = N3.frac (12361617898765118044708901931017308647622656503889829452395104323389869807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12361617898765118044708901931017308647622656503889829452395104323389869807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12361617898765118044708901931017308647622656503889829452395104323389869807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH3)) = q11EdgeS000G019082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P07AtanDown ^ 2) 2 3 q11EdgeS000G019082P07AtanH3 q11EdgeS000G019082P07AtanH2 q11EdgeS000G019082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e650e5af82f56df : q11EdgeS000G019082P07AtanH1 = N3.frac (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanH1_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 1 5 = q11EdgeS000G019082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH1 = N3.frac (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e650e5af82f56df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P07AtanH2 = N3.frac (12361617898765118044708901931017308647622656503889829452395104323389869807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45776d1d521e6ddb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-864188388076897251225 : Int) * (12361617898765118044708901931017308647622656503889829452395104323389869807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-2136553329191269798159099157713339274814161831854774372048348869889070559831399115633784252715 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH2) = N3.frac (-2136553329191269798159099157713339274814161831854774372048348869889070559831399115633784252715) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-2136553329191269798159099157713339274814161831854774372048348869889070559831399115633784252715 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH2)) = N3.frac (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH2)) = q11EdgeS000G019082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P07AtanDown ^ 2) 1 4 q11EdgeS000G019082P07AtanH2 q11EdgeS000G019082P07AtanH1 q11EdgeS000G019082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a259796065294b1a : q11EdgeS000G019082P07AtanH0 = N3.frac (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanH0_exact : hsum (-q11EdgeS000G019082P07AtanDown ^ 2) 0 6 = q11EdgeS000G019082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge8 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (-864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P07AtanH0 = N3.frac (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a259796065294b1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P07AtanH1 = N3.frac (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e650e5af82f56df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-864188388076897251225 : Int) * (14945499591458796767370674645713724784394489171001005066513146208145870868784989652813833255797887 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-4305242400315567994527072093269511860610235772315635636032611624584350617894802966768411528423406161454168601487720525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH1) = N3.frac (-4305242400315567994527072093269511860610235772315635636032611624584350617894802966768411528423406161454168601487720525) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-4305242400315567994527072093269511860610235772315635636032611624584350617894802966768411528423406161454168601487720525 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH1)) = N3.frac (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P07AtanDown ^ 2)) * q11EdgeS000G019082P07AtanH1)) = q11EdgeS000G019082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P07AtanDown ^ 2) 0 5 q11EdgeS000G019082P07AtanH1 q11EdgeS000G019082P07AtanH0 q11EdgeS000G019082P07AtanH1_exact hBridge33
theorem q11EdgeS000G019082P07AtanP0_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_25a45daf00b2b69e : q11EdgeS000G019082P07AtanP1 = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanP1_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP1 = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25a45daf00b2b69e
  have hBridge2 : q11EdgeS000G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge10 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (864188388076897251225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07AtanP0 * (q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (864188388076897251225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (864188388076897251225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P07AtanP0 * (q11EdgeS000G019082P07AtanDown ^ 2)) = q11EdgeS000G019082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07AtanDown ^ 2) 0 q11EdgeS000G019082P07AtanP0 q11EdgeS000G019082P07AtanP1 q11EdgeS000G019082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dabdcb840315b655 : q11EdgeS000G019082P07AtanP2 = N3.frac (746821570086945967161440737845960764000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanP2_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP2 = N3.frac (746821570086945967161440737845960764000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dabdcb840315b655
  have hBridge2 : q11EdgeS000G019082P07AtanP1 = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25a45daf00b2b69e
  have hBridge3 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge10 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (864188388076897251225 : Int) * (864188388076897251225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (746821570086945967161440737845960764000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07AtanP1 * (q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (746821570086945967161440737845960764000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (746821570086945967161440737845960764000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (746821570086945967161440737845960764000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P07AtanP1 * (q11EdgeS000G019082P07AtanDown ^ 2)) = q11EdgeS000G019082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07AtanDown ^ 2) 1 q11EdgeS000G019082P07AtanP1 q11EdgeS000G019082P07AtanP2 q11EdgeS000G019082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a7ca9f8e7e7fed5 : q11EdgeS000G019082P07AtanP3 = N3.frac (645394528834495381099571236126445333504038759963348996682015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanP3_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP3 = N3.frac (645394528834495381099571236126445333504038759963348996682015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a7ca9f8e7e7fed5
  have hBridge2 : q11EdgeS000G019082P07AtanP2 = N3.frac (746821570086945967161440737845960764000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dabdcb840315b655
  have hBridge3 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge10 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (746821570086945967161440737845960764000625 : Int) * (864188388076897251225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (645394528834495381099571236126445333504038759963348996682015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07AtanP2 * (q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (645394528834495381099571236126445333504038759963348996682015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645394528834495381099571236126445333504038759963348996682015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (645394528834495381099571236126445333504038759963348996682015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P07AtanP2 * (q11EdgeS000G019082P07AtanDown ^ 2)) = q11EdgeS000G019082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07AtanDown ^ 2) 2 q11EdgeS000G019082P07AtanP2 q11EdgeS000G019082P07AtanP3 q11EdgeS000G019082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa580fb325bfd226 : q11EdgeS000G019082P07AtanP4 = N3.frac (557742457547131147408910831805796003015176710138934486601087551149771146955000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanP4_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP4 = N3.frac (557742457547131147408910831805796003015176710138934486601087551149771146955000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa580fb325bfd226
  have hBridge2 : q11EdgeS000G019082P07AtanP3 = N3.frac (645394528834495381099571236126445333504038759963348996682015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a7ca9f8e7e7fed5
  have hBridge3 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge10 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (645394528834495381099571236126445333504038759963348996682015625 : Int) * (864188388076897251225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (557742457547131147408910831805796003015176710138934486601087551149771146955000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07AtanP3 * (q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (557742457547131147408910831805796003015176710138934486601087551149771146955000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557742457547131147408910831805796003015176710138934486601087551149771146955000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (557742457547131147408910831805796003015176710138934486601087551149771146955000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P07AtanP3 * (q11EdgeS000G019082P07AtanDown ^ 2)) = q11EdgeS000G019082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07AtanDown ^ 2) 3 q11EdgeS000G019082P07AtanP3 q11EdgeS000G019082P07AtanP4 q11EdgeS000G019082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ee6541efe92466e7 : q11EdgeS000G019082P07AtanP5 = N3.frac (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanP5_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP5 = N3.frac (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee6541efe92466e7
  have hBridge2 : q11EdgeS000G019082P07AtanP4 = N3.frac (557742457547131147408910831805796003015176710138934486601087551149771146955000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa580fb325bfd226
  have hBridge3 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge10 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (557742457547131147408910831805796003015176710138934486601087551149771146955000390625 : Int) * (864188388076897251225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07AtanP4 * (q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P07AtanP4 * (q11EdgeS000G019082P07AtanDown ^ 2)) = q11EdgeS000G019082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07AtanDown ^ 2) 4 q11EdgeS000G019082P07AtanP4 q11EdgeS000G019082P07AtanP5 q11EdgeS000G019082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_351206c7980d67cc : q11EdgeS000G019082P07AtanP6 = N3.frac (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanP6_exact : (q11EdgeS000G019082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P07AtanP6 = N3.frac (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_351206c7980d67cc
  have hBridge2 : q11EdgeS000G019082P07AtanP5 = N3.frac (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee6541efe92466e7
  have hBridge3 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29397081285 : Int) * (29397081285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (864188388076897251225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P07AtanDown ^ 2) = (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanDown) := pow_two q11EdgeS000G019082P07AtanDown
  have hBridge10 : (q11EdgeS000G019082P07AtanDown ^ 2) = N3.frac (864188388076897251225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481994555349702562180747669694315500939522716325067950980724099744968499834936885602244121307863759765625 : Int) * (864188388076897251225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P07AtanP5 * (q11EdgeS000G019082P07AtanDown ^ 2)) = N3.frac (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P07AtanP5 * (q11EdgeS000G019082P07AtanDown ^ 2)) = q11EdgeS000G019082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P07AtanDown ^ 2) 5 q11EdgeS000G019082P07AtanP5 q11EdgeS000G019082P07AtanP6 q11EdgeS000G019082P07AtanP5_exact hBridge19
def q11EdgeS000G019082P07AtanSeries : QI := ⟨((642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Rat) / (7 * 2 ^ 520)), ((642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Rat) / (7 * 2 ^ 520))⟩
def q11EdgeS000G019082P07AtanShifted : QI := ⟨((642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Rat) / (7 * 2 ^ 520)), ((642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Rat) / (7 * 2 ^ 520))⟩
def q11EdgeS000G019082P07AtanPositive : QI := ⟨((3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961 : Rat) / (667572021484375 * 2 ^ 520)), ((3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527 : Rat) / (667572021484375 * 2 ^ 520))⟩
def q11EdgeS000G019082P07AtanValue : QI := ⟨((1697718746625 : Rat) / 1099511627776), ((1697718746627 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e12359043b47004e : q11EdgeS000G019082P07AtanSeries.lo = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db7377dba3eaff2d : q11EdgeS000G019082P07AtanSeries.hi = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanSeries_exact : atser q11EdgeS000G019082P07AtanRatio = q11EdgeS000G019082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P07AtanRatio q11EdgeS000G019082P07AtanDown q11EdgeS000G019082P07AtanUp q11EdgeS000G019082P07AtanH0 q11EdgeS000G019082P07AtanP6 q11EdgeS000G019082P07AtanSeries
    q11EdgeS000G019082P07AtanDown_exact q11EdgeS000G019082P07AtanUp_exact q11EdgeS000G019082P07AtanH0_exact q11EdgeS000G019082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07AtanDown = N3.frac (29397081285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P07AtanUp = N3.frac (14698540643) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P07AtanH0 = N3.frac (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a259796065294b1a
  have hBridge7 : q11EdgeS000G019082P07AtanP6 = N3.frac (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_351206c7980d67cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29397081285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29397081285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (29397081285 : Int) * (18071443904208044559596907131927813608447330314032248954178582884159949003499993559440749061432541413889868035207744733107 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (531247705389321639469372305791878155399855331882850598617344041451759759797344060163856179300219878488249278668925313780677109602495 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanH0) = N3.frac (531247705389321639469372305791878155399855331882850598617344041451759759797344060163856179300219878488249278668925313780677109602495) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29397081285 : Int) * (416534097849500289902258338960926102935155719740499958397338137823116265213633174411862269099694085895464901665270312744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12244886732455903718887753095503427086863049777344156383545667565216681800490792318358097192948250811702753727118483245236873360595703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) = N3.frac (12244886732455903718887753095503427086863049777344156383545667565216681800490792318358097192948250811702753727118483245236873360595703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12244886732455903718887753095503427086863049777344156383545667565216681800490792318358097192948250811702753727118483245236873360595703125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (941914364035069516837519468884879006681773059795704337195820581939744753883907101412161322534480831669442594393729480402836412353515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) / (13 : Rat)) = N3.frac (941914364035069516837519468884879006681773059795704337195820581939744753883907101412161322534480831669442594393729480402836412353515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : ((531247705389321639469372305791878155399855331882850598617344041451759759797344060163856179300219878488249278668925313780677109602495 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (941914364035069516837519468884879006681773059795704337195820581939744753883907101412161322534480831669442594393729480402836412353515625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((7 * 2 ^ 520 : Nat) : Int) : Int) = (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanH0) - ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) / (13 : Rat))) = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt37 : ((531247705389321639469372305791878155399855331882850598617344041451759759797344060163856179300219878488249278668925313780677109602495 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (941914364035069516837519468884879006681773059795704337195820581939744753883907101412161322534480831669442594393729480402836412353515625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((7 * 2 ^ 520 : Nat) : Int) : Int) = (642239067656176715584515528032005925864102959837128195657185891376696161565136593858871206262882980359733713555856226399518466951520530101297263626256118495 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanH0) + ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) / (13 : Rat))) = N3.frac (642239067656176715584515528032005925864102959837128195657185891376696161565136593858871206262882980359733713555856226399518466951520530101297263626256118495) (((7 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14698540643 : Int) * 1099511627776 - (29397081285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P07AtanUp - q11EdgeS000G019082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt47 : ((642239067656176715584515528032005925864102959837128195657185891376696161565136593858871206262882980359733713555856226399518466951520530101297263626256118495 : Int) * 1099511627776 + (1 : Int) * ((7 * 2 ^ 520 : Nat) : Int)) * (((7 * 2 ^ 520 : Nat) : Int) : Int) = (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * ((7 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanH0) + ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P07AtanUp - q11EdgeS000G019082P07AtanDown)) = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P07AtanSeries.lo = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12359043b47004e
  have hBridge52 : q11EdgeS000G019082P07AtanSeries.hi = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db7377dba3eaff2d
  have hInt53 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt54 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt55 : (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * ((7 * 2 ^ 520 : Nat) : Int) = (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanH0) - ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) / (13 : Rat))) = q11EdgeS000G019082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt58 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt59 : (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * ((7 * 2 ^ 520 : Nat) : Int) = (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanH0) + ((q11EdgeS000G019082P07AtanDown * q11EdgeS000G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P07AtanUp - q11EdgeS000G019082P07AtanDown)) = q11EdgeS000G019082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d0569e18251d4f69 : q11EdgeS000G019082P07AtanShifted.lo = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a25dcaf988ba00f : q11EdgeS000G019082P07AtanShifted.hi = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanShifted_exact : atanS q11EdgeS000G019082P07AtanReduced = q11EdgeS000G019082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P07AtanReduced q11EdgeS000G019082P07AtanRatio q11EdgeS000G019082P07AtanIndex q11EdgeS000G019082P07AtanSeries q11EdgeS000G019082P07AtanShifted
    q11EdgeS000G019082P07AtanIndex_exact q11EdgeS000G019082P07AtanRatio_exact q11EdgeS000G019082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07AtanSeries.lo = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12359043b47004e
  have hBridge5 : q11EdgeS000G019082P07AtanSeries.hi = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db7377dba3eaff2d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt8 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt9 : ((0 : Int) * ((7 * 2 ^ 520 : Nat) : Int) + (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * 1) * (((7 * 2 ^ 520 : Nat) : Int) : Int) = (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * 1 * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P07AtanSeries.lo) = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt13 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : ((0 : Int) * ((7 * 2 ^ 520 : Nat) : Int) + (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * 1) * (((7 * 2 ^ 520 : Nat) : Int) : Int) = (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * 1 * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P07AtanSeries.hi) = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P07AtanShifted.lo = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0569e18251d4f69
  have hBridge17 : q11EdgeS000G019082P07AtanShifted.hi = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a25dcaf988ba00f
  have hInt18 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt19 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt20 : (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * ((7 * 2 ^ 520 : Nat) : Int) = (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P07AtanSeries.lo) = q11EdgeS000G019082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt24 : (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * ((7 * 2 ^ 520 : Nat) : Int) = (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P07AtanSeries.hi) = q11EdgeS000G019082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4afdabfec95302e0 : q11EdgeS000G019082P07AtanPositive.lo = N3.frac (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e13ece7d2b78886 : q11EdgeS000G019082P07AtanPositive.hi = N3.frac (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P07AtanPositive_exact : atanP q11EdgeS000G019082P07AtanMagnitude = q11EdgeS000G019082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P07AtanMagnitude q11EdgeS000G019082P07AtanReduced q11EdgeS000G019082P07AtanShifted q11EdgeS000G019082P07AtanPositive
    q11EdgeS000G019082P07AtanReduced_exact q11EdgeS000G019082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07AtanMagnitude = N3.frac (50043543215753561147) (1337988676562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1337988676562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337988676562499999 rfl
  have hInt7 : (1 : Int) * 1337988676562500000 < (50043543215753561147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48705554539191061146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P07AtanShifted.lo = N3.frac (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0569e18251d4f69
  have hBridge24 : q11EdgeS000G019082P07AtanShifted.hi = N3.frac (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727) (((7 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a25dcaf988ba00f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt33 : ((157079632679489661923 : Int) * ((7 * 2 ^ 520 : Nat) : Int) - (642239067678028955436727473651677106472655123977368382655840689432710260282514196030609565603725123081178157353975014917368313311788665931052281623400149727 : Int) * 100000000000000000000) * (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) = (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961 : Int) * 100000000000000000000 * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P07AtanShifted.hi) = N3.frac (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((7 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt42 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt43 : ((314159265358979323847 : Int) * ((7 * 2 ^ 520 : Nat) : Int) - (642239067656176715571328726935514952628377687272739889563641068539556300844395105711714779708508280939963455040373494756146270630008317375657553853306899745 : Int) * 200000000000000000000) * (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) = (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527 : Int) * 200000000000000000000 * ((7 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P07AtanShifted.lo) = N3.frac (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P07AtanPositive.lo = N3.frac (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4afdabfec95302e0
  have hBridge46 : q11EdgeS000G019082P07AtanPositive.hi = N3.frac (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e13ece7d2b78886
  have hInt47 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt48 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt49 : (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) = (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P07AtanShifted.hi) = q11EdgeS000G019082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt52 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt53 : (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) = (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P07AtanShifted.lo) = q11EdgeS000G019082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P07AtanValue_exact : atanI q11EdgeS000G019082P07AtanArgument = q11EdgeS000G019082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P07AtanArgument q11EdgeS000G019082P07AtanMagnitude q11EdgeS000G019082P07AtanPositive q11EdgeS000G019082P07AtanValue
    q11EdgeS000G019082P07AtanMagnitude_exact q11EdgeS000G019082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07AtanArgument = N3.frac (50043543215753561147) (1337988676562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1337988676562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337988676562499999 rfl
  have hInt7 : (0 : Int) * 1337988676562500000 ≤ (50043543215753561147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50043543215753561147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P07AtanPositive.lo = N3.frac (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4afdabfec95302e0
  have hBridge10 : q11EdgeS000G019082P07AtanPositive.hi = N3.frac (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e13ece7d2b78886
  have hInt11 : 0 < ((667572021484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt12 : (1697718746625 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) ≤ (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 797079856747944792547148808600604554315341756682176910771336648018498631513531396692111579604677664538591106397460697066108092411990110234266725958785281740569346347892736 rfl
  have hInt13 : (3538032269749998197284304482140312674159764075708581538837599699843364017930372401912547578307666787867002256765453318501033649609641767255367688322265872098849272589850961 : Int) * 1099511627776 < ((1697718746625 : Int)+1) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1494293568779354516462083979178714852236307675547968441866967309648795025969740791726177485023455245467029572491831352640343987170129664903063243353777918259430653652107263 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P07AtanPositive.lo) = N3.frac (1697718746625) 1099511627776 := root129_rdn_cert (1697718746625 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((667572021484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt16 : ((1697718746627 : Int)-1) * ((667572021484375 * 2 ^ 520 : Nat) : Int) < (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 797079870727639731923510555632498716283694206551814457144379880211836902365946335640278098376493444942567587985303659842565595857011686677650765088009124246991805142269951 rfl
  have hInt17 : (3538032269752082189287319304696660313611407132643753893954864899375459145427332298081699055320746986446157176964387585056183178888504840944928040891854370333476046948132527 : Int) * 1099511627776 ≤ (1697718746627 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1494293554799659577085722232146820690267955225678330895493924077455456755117325852778010966251639465063053090903988389863886483725108088459679204224554075753008194857730048 rfl
  have hBridge18 : (rup q11EdgeS000G019082P07AtanPositive.hi) = N3.frac (1697718746627) 1099511627776 := root129_rup_cert (1697718746627 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P07AtanValue.lo = N3.frac (1697718746625) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G019082P07AtanValue.hi = N3.frac (1697718746627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697718746625 : Int) * 1099511627776 = (1697718746625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P07AtanPositive.lo) = q11EdgeS000G019082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697718746627 : Int) * 1099511627776 = (1697718746627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P07AtanPositive.hi) = q11EdgeS000G019082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P07 : EV := ⟨⟨((-1001083842525 : Rat) / 1099511627776), ((-1001083842523 : Rat) / 1099511627776)⟩, ⟨((545059043011 : Rat) / 2199023255552), ((272529521507 : Rat) / 1099511627776)⟩, ⟨((1697718746625 : Rat) / 1099511627776), ((1697718746627 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G019082P07AtU_exact : edge q11EdgeS000G019082P07U q11EdgeS000G019082Y = q11EdgeS000G019082P07 := by
  refine q11Edge082_exact q11EdgeS000G019082P07U q11EdgeS000G019082Y q11EdgeS000G019082P07LogArgument q11EdgeS000G019082P07AtanArgument q11EdgeS000G019082P07LogValue q11EdgeS000G019082P07AtanValue q11EdgeS000G019082P07
    q11EdgeS000G019082P07LogArgument_exact q11EdgeS000G019082P07AtanArgument_exact q11EdgeS000G019082P07LogValue_exact q11EdgeS000G019082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P07U = N3.frac (50043543215753561147) (39071239244233405625) := rfl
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
  have hInt17 : 0 < (39071239244233405625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39071239244233405624 rfl
  have hInt18 : (0 : Int) * 39071239244233405625 ≤ (50043543215753561147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50043543215753561147 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P07LogValue.lo = N3.frac (545059043011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082P07LogValue.hi = N3.frac (272529521507) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545059043011 : Int) * (2199023255552 : Int) = (545059043011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) = N3.frac (545059043011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272529521507 : Int) * (1099511627776 : Int) = (272529521507 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) = N3.frac (272529521507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P07AtanValue.lo = N3.frac (1697718746625) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G019082P07AtanValue.hi = N3.frac (1697718746627) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545059043011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653964212541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653964212541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50043543215753561147 : Int) * (-1653964212541 : Int) * (85918563721305207680039649280000 : Int) = (-82770229547605341628414347744527 : Int) * 39071239244233405625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82770229547605341628414347744527) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (1697718746625 : Int) * (2147964093032630192000991232 : Int) = (113576422948606500673828125 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.lo) = N3.frac (113576422948606500673828125) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82770229547605341628414347744527 : Int) * 2147964093032630192000991232 + (113576422948606500673828125 : Int) * 85918563721305207680039649280000) * (85918563721305207680039649280000 : Int) = (-78227172629661081601461222744527 : Int) * 85918563721305207680039649280000 * 2147964093032630192000991232 := rfl
  have hBridge57 : ((q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.lo)) = N3.frac (-78227172629661081601461222744527) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272529521507 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826982106269 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) - (1 : Rat)) = N3.frac (-826982106269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39071239244233405625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42959281860652603840019824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50043543215753561147 : Int) * (-826982106269 : Int) * (42959281860652603840019824640000 : Int) = (-41385114773727605499383543530543 : Int) * 39071239244233405625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41385114773727605499383543530543) (42959281860652603840019824640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (1697718746627 : Int) * (2147964093032630192000991232 : Int) = (113576422948740299541484375 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.hi) = N3.frac (113576422948740299541484375) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42959281860652603840019824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42959281860652603840019824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41385114773727605499383543530543 : Int) * 2147964093032630192000991232 + (113576422948740299541484375 : Int) * 42959281860652603840019824640000) * (42959281860652603840019824640000 : Int) = (-39113586314752799508553856030543 : Int) * 42959281860652603840019824640000 * 2147964093032630192000991232 := rfl
  have hBridge77 : ((q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.hi)) = N3.frac (-39113586314752799508553856030543) (42959281860652603840019824640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85918563721305207680039649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1001083842525 : Int) * 85918563721305207680039649280000 ≤ (-78227172629661081601461222744527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470261807838925597553666818048 rfl
  have hInt80 : (-78227172629661081601461222744527 : Int) * 1099511627776 < ((-1001083842525 : Int)+1) * 85918563721305207680039649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85448301913466282082485982461951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.lo))) = N3.frac (-1001083842525) 1099511627776 := root129_rdn_cert (-1001083842525 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42959281860652603840019824640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1001083842523 : Int)-1) * 42959281860652603840019824640000 < (-39113586314752799508553856030543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42753303749940739043967088197631 rfl
  have hInt84 : (-39113586314752799508553856030543 : Int) * 1099511627776 ≤ (-1001083842523 : Int) * 42959281860652603840019824640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205978110711864796052736442368 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.hi))) = N3.frac (-1001083842523) 1099511627776 := root129_rup_cert (-1001083842523 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P07.g.lo = N3.frac (-1001083842525) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1001083842525 : Int) * 1099511627776 = (-1001083842525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.lo))) = q11EdgeS000G019082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P07.g.hi = N3.frac (-1001083842523) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1001083842523 : Int) * 1099511627776 = (-1001083842523 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P07AtanValue.hi))) = q11EdgeS000G019082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P07.l.lo = N3.frac (545059043011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545059043011 : Int) * 2199023255552 = (545059043011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.lo) = q11EdgeS000G019082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P07.l.hi = N3.frac (272529521507) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272529521507 : Int) * 1099511627776 = (272529521507 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P07LogValue.hi) = q11EdgeS000G019082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P07.a.lo = N3.frac (1697718746625) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697718746625 : Int) * 1099511627776 = (1697718746625 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G019082P07AtanValue.lo = q11EdgeS000G019082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P07.a.hi = N3.frac (1697718746627) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697718746627 : Int) * 1099511627776 = (1697718746627 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G019082P07AtanValue.hi = q11EdgeS000G019082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P07_exact : edge (q11EdgeS000G019082X - pinnedEdge 7) q11EdgeS000G019082Y = q11EdgeS000G019082P07 := by
  rw [q11EdgeS000G019082P07U_exact]
  exact q11EdgeS000G019082P07AtU_exact

end Li2Lean.P0.Q11Data
end
