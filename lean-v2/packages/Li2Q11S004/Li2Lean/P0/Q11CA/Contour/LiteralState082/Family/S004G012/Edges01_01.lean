/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082P01U : Rat := ((4932235974043288908623 : Rat) / 2778492052468985322500)
def q11EdgeS004G012082P01LogArgument : Rat := ((27978052134528265725078617737213770443756129 : Rat) / 7720018085633314686361760772720429006250000)
def q11EdgeS004G012082P01AtanArgument : Rat := ((4932235974043288908623 : Rat) / 1910785291675000000000)
theorem q11EdgeS004G012082P01U_exact : q11EdgeS004G012082X - pinnedEdge 1 = q11EdgeS004G012082P01U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (12 : Int) * 5556984104937970645000) * (2778492052468985322500 : Int) = (4932235974043288908623 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 1) = N3.frac (4932235974043288908623) (2778492052468985322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P01U = N3.frac (4932235974043288908623) (2778492052468985322500) := rfl
  have hInt9 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4932235974043288908623 : Int) * 2778492052468985322500 = (4932235974043288908623 : Int) * 2778492052468985322500 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 1) = q11EdgeS004G012082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P01LogArgument_exact : q11EdgeS004G012082P01U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P01LogArgument := by
  have hBridge1 : q11EdgeS004G012082P01U = N3.frac (4932235974043288908623) (2778492052468985322500) := rfl
  have hInt2 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4932235974043288908623 : Int) * (4932235974043288908623 : Int) * (7720018085633314686361760772720429006250000 : Int) = (24326951703646750900772992737213770443756129 : Int) * 2778492052468985322500 * 2778492052468985322500 := rfl
  have hBridge6 : (q11EdgeS004G012082P01U * q11EdgeS004G012082P01U) = N3.frac (24326951703646750900772992737213770443756129) (7720018085633314686361760772720429006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01U ^ 2) = (q11EdgeS004G012082P01U * q11EdgeS004G012082P01U) := pow_two q11EdgeS004G012082P01U
  have hBridge8 : (q11EdgeS004G012082P01U ^ 2) = N3.frac (24326951703646750900772992737213770443756129) (7720018085633314686361760772720429006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24326951703646750900772992737213770443756129 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 7720018085633314686361760772720429006250000) * (7720018085633314686361760772720429006250000 : Int) = (27978052134528265725078617737213770443756129 : Int) * 7720018085633314686361760772720429006250000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P01U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (27978052134528265725078617737213770443756129) (7720018085633314686361760772720429006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P01LogArgument = N3.frac (27978052134528265725078617737213770443756129) (7720018085633314686361760772720429006250000) := rfl
  have hInt23 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27978052134528265725078617737213770443756129 : Int) * 7720018085633314686361760772720429006250000 = (27978052134528265725078617737213770443756129 : Int) * 7720018085633314686361760772720429006250000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P01U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P01AtanArgument_exact : q11EdgeS004G012082P01U / q11EdgeS004G012082Y = q11EdgeS004G012082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P01U = N3.frac (4932235974043288908623) (2778492052468985322500) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910785291675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4932235974043288908623 : Int) * 1111396820987594129 * (1910785291675000000000 : Int) = (4932235974043288908623 : Int) * 2778492052468985322500 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P01U / q11EdgeS004G012082Y) = N3.frac (4932235974043288908623) (1910785291675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P01AtanArgument = N3.frac (4932235974043288908623) (1910785291675000000000) := rfl
  have hInt10 : (1910785291675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1910785291675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4932235974043288908623 : Int) * 1910785291675000000000 = (4932235974043288908623 : Int) * 1910785291675000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P01U / q11EdgeS004G012082Y) = q11EdgeS004G012082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P01LogK : Int := 2
def q11EdgeS004G012082P01LogDown : Rat := ((996182693589 : Rat) / 1099511627776)
def q11EdgeS004G012082P01LogUp : Rat := ((498091346795 : Rat) / 549755813888)
def q11EdgeS004G012082P01LogY : Rat := ((-103328934187 : Rat) / 2095694321365)
theorem q11EdgeS004G012082P01LogK_exact : logRed q11EdgeS004G012082P01LogArgument = q11EdgeS004G012082P01LogK := by
  have hBridge1 : q11EdgeS004G012082P01LogArgument = N3.frac (27978052134528265725078617737213770443756129) (7720018085633314686361760772720429006250000) := rfl
  have hInt2 : (7720018085633314686361760772720429006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1117725356442744031458370794689531330890031 : Int) * 27978052134528265725078617737213770443756129 + (4050738994100930114393278899079785151491725 : Int) * 7720018085633314686361760772720429006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P01LogArgument.num = (27978052134528265725078617737213770443756129 : Int) ∧ q11EdgeS004G012082P01LogArgument.den = (7720018085633314686361760772720429006250000 : Nat) := N3.canonical hInt2 (-1117725356442744031458370794689531330890031) (4050738994100930114393278899079785151491725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27978052134528265725078617737213770443756129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27978052134528265725078617737213770443756129 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27978052134528265725078617737213770443756129 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7720018085633314686361760772720429006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7720018085633314686361760772720429006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7720018085633314686361760772720429006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27978052134528265725078617737213770443756129 : Int) * 1 * (30880072342533258745447043090881716025000000 : Int) = (27978052134528265725078617737213770443756129 : Int) * 7720018085633314686361760772720429006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P01LogArgument / pow2z (2 : Int)) = N3.frac (27978052134528265725078617737213770443756129) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (27978052134528265725078617737213770443756129 : Int) * 3 ≤ (4 : Int) * 30880072342533258745447043090881716025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39586132966548237806552319151885552768731613 rfl
  have hBridge42 : (q11EdgeS004G012082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt45 : (2 : Int) * 30880072342533258745447043090881716025000000 ≤ (27978052134528265725078617737213770443756129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22174011718518279684341767029877879281268387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27978052134528265725078617737213770443756129 : Int) - (Nat.log2 7720018085633314686361760772720429006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G012082P01LogDown_exact : rdn (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK) = q11EdgeS004G012082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogArgument = N3.frac (27978052134528265725078617737213770443756129) (7720018085633314686361760772720429006250000) := rfl
  have hInt10 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27978052134528265725078617737213770443756129 : Int) * 1 * (30880072342533258745447043090881716025000000 : Int) = (27978052134528265725078617737213770443756129 : Int) * 7720018085633314686361760772720429006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK) = N3.frac (27978052134528265725078617737213770443756129) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30880072342533258745447043090881716025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996182693589 : Int) * 30880072342533258745447043090881716025000000 ≤ (27978052134528265725078617737213770443756129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29002032406133617586078556721613188641639104 rfl
  have hInt18 : (27978052134528265725078617737213770443756129 : Int) * 1099511627776 < ((996182693589 : Int)+1) * 30880072342533258745447043090881716025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1878039936399641159368486369268527383360895 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK)) = N3.frac (996182693589) 1099511627776 := root129_rdn_cert (996182693589 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P01LogDown = N3.frac (996182693589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996182693589 : Int) * 1099511627776 = (996182693589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK)) = q11EdgeS004G012082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P01LogUp_exact : rup (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK) = q11EdgeS004G012082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogArgument = N3.frac (27978052134528265725078617737213770443756129) (7720018085633314686361760772720429006250000) := rfl
  have hInt10 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27978052134528265725078617737213770443756129 : Int) * 1 * (30880072342533258745447043090881716025000000 : Int) = (27978052134528265725078617737213770443756129 : Int) * 7720018085633314686361760772720429006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK) = N3.frac (27978052134528265725078617737213770443756129) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30880072342533258745447043090881716025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996182693590 : Int)-1) * 30880072342533258745447043090881716025000000 < (27978052134528265725078617737213770443756129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29002032406133617586078556721613188641639103 rfl
  have hInt18 : (27978052134528265725078617737213770443756129 : Int) * 1099511627776 ≤ (996182693590 : Int) * 30880072342533258745447043090881716025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1878039936399641159368486369268527383360896 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK)) = N3.frac (996182693590) 1099511627776 := root129_rup_cert (996182693590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P01LogUp = N3.frac (498091346795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996182693590 : Int) * 549755813888 = (498091346795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P01LogArgument / pow2z q11EdgeS004G012082P01LogK)) = q11EdgeS004G012082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P01LogY_exact : logCoordinate q11EdgeS004G012082P01LogDown = q11EdgeS004G012082P01LogY := by
  have hBridge1 : q11EdgeS004G012082P01LogDown = N3.frac (996182693589) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((996182693589 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-103328934187 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P01LogDown - (1 : Rat)) = N3.frac (-103328934187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((996182693589 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2095694321365 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P01LogDown + (1 : Rat)) = N3.frac (2095694321365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-103328934187 : Int) * 1099511627776 * (2095694321365 : Int) = (-103328934187 : Int) * 1099511627776 * (2095694321365 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P01LogDown - (1 : Rat)) / (q11EdgeS004G012082P01LogDown + (1 : Rat))) = N3.frac (-103328934187) (2095694321365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P01LogDown = ((q11EdgeS004G012082P01LogDown - (1 : Rat)) / (q11EdgeS004G012082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P01LogDown = N3.frac (-103328934187) (2095694321365) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt23 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-103328934187 : Int) * 2095694321365 = (-103328934187 : Int) * 2095694321365 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P01LogDown = q11EdgeS004G012082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P01LogH0 : Rat := ((1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812 : Rat) / 1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125)
def q11EdgeS004G012082P01LogH1 : Rat := ((86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623 : Rat) / 257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125)
def q11EdgeS004G012082P01LogH2 : Rat := ((11762123871567320108965941196310219811002580623670720621788751066150693984992 : Rat) / 58708482413708454266402944001503253868800523655917597540959154511233954328125)
def q11EdgeS004G012082P01LogH3 : Rat := ((1913237814753681203494558280853615906681580779073343 : Rat) / 13367339584096268319833206109881523224074367888633125)
def q11EdgeS004G012082P01LogH4 : Rat := ((48407373392378579246254196 : Rat) / 434801534171549281650859275)
def q11EdgeS004G012082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P01LogP1 : Rat := ((10676868640221377350969 : Rat) / 4391934688601507895463225)
def q11EdgeS004G012082P01LogP2 : Rat := ((113995523960542683392383387355842051805238961 : Rat) / 19289090308941224126743443160002198014537327400625)
def q11EdgeS004G012082P01LogP3 : Rat := ((1217115234899922800810295109845623228396690573202100505502209903209 : Rat) / 84716424839406138912558360752529947862627018262507355758959818919529515625)
def q11EdgeS004G012082P01LogP4 : Rat := ((12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521 : Rat) / 372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625)
def q11EdgeS004G012082P01LogP5 : Rat := ((138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849 : Rat) / 1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625)
def q11EdgeS004G012082P01LogP6 : Rat := ((1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681 : Rat) / 7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625)
theorem q11EdgeS004G012082P01LogH6_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 6 0 = q11EdgeS004G012082P01LogH6 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P01LogH5_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 5 1 = q11EdgeS004G012082P01LogH5 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10676868640221377350969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4391934688601507895463225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH6)) = q11EdgeS004G012082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 5 0 q11EdgeS004G012082P01LogH6 q11EdgeS004G012082P01LogH5 q11EdgeS004G012082P01LogH6_exact hBridge32
theorem q11EdgeS004G012082P01LogH4_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 4 2 = q11EdgeS004G012082P01LogH4 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH4 = N3.frac (48407373392378579246254196) (434801534171549281650859275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48311281574616586850095475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10676868640221377350969 : Int) * (1 : Int) * (48311281574616586850095475 : Int) = (10676868640221377350969 : Int) * 4391934688601507895463225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH5) = N3.frac (10676868640221377350969) (48311281574616586850095475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48311281574616586850095475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (434801534171549281650859275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48311281574616586850095475 + (10676868640221377350969 : Int) * 9) * (434801534171549281650859275 : Int) = (48407373392378579246254196 : Int) * 9 * 48311281574616586850095475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH5)) = N3.frac (48407373392378579246254196) (434801534171549281650859275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434801534171549281650859275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434801534171549281650859275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48407373392378579246254196 : Int) * 434801534171549281650859275 = (48407373392378579246254196 : Int) * 434801534171549281650859275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH5)) = q11EdgeS004G012082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 4 1 q11EdgeS004G012082P01LogH5 q11EdgeS004G012082P01LogH4 q11EdgeS004G012082P01LogH5_exact hBridge32
theorem q11EdgeS004G012082P01LogH3_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 3 3 = q11EdgeS004G012082P01LogH3 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH3 = N3.frac (1913237814753681203494558280853615906681580779073343) (13367339584096268319833206109881523224074367888633125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P01LogH4 = N3.frac (48407373392378579246254196) (434801534171549281650859275) := rfl
  have hInt19 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434801534171549281650859275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1909619940585181188547600872840217603439195412661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10676868640221377350969 : Int) * (48407373392378579246254196 : Int) * (1909619940585181188547600872840217603439195412661875 : Int) = (516839166928573563851058287628329034626480915924 : Int) * 4391934688601507895463225 * 434801534171549281650859275 := rfl
  have hBridge23 : ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH4) = N3.frac (516839166928573563851058287628329034626480915924) (1909619940585181188547600872840217603439195412661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1909619940585181188547600872840217603439195412661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13367339584096268319833206109881523224074367888633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1909619940585181188547600872840217603439195412661875 + (516839166928573563851058287628329034626480915924 : Int) * 7) * (13367339584096268319833206109881523224074367888633125 : Int) = (1913237814753681203494558280853615906681580779073343 : Int) * 7 * 1909619940585181188547600872840217603439195412661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH4)) = N3.frac (1913237814753681203494558280853615906681580779073343) (13367339584096268319833206109881523224074367888633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13367339584096268319833206109881523224074367888633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13367339584096268319833206109881523224074367888633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1913237814753681203494558280853615906681580779073343 : Int) * 13367339584096268319833206109881523224074367888633125 = (1913237814753681203494558280853615906681580779073343 : Int) * 13367339584096268319833206109881523224074367888633125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH4)) = q11EdgeS004G012082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 3 2 q11EdgeS004G012082P01LogH4 q11EdgeS004G012082P01LogH3 q11EdgeS004G012082P01LogH4_exact hBridge32
theorem q11EdgeS004G012082P01LogH2_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 2 4 = q11EdgeS004G012082P01LogH2 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH2 = N3.frac (11762123871567320108965941196310219811002580623670720621788751066150693984992) (58708482413708454266402944001503253868800523655917597540959154511233954328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P01LogH3 = N3.frac (1913237814753681203494558280853615906681580779073343) (13367339584096268319833206109881523224074367888633125) := rfl
  have hInt19 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13367339584096268319833206109881523224074367888633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10676868640221377350969 : Int) * (1913237814753681203494558280853615906681580779073343 : Int) * (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) = (20427388825629255685352396009569037242475892487201113596920163903903119367 : Int) * 4391934688601507895463225 * 13367339584096268319833206109881523224074367888633125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH3) = N3.frac (20427388825629255685352396009569037242475892487201113596920163903903119367) (58708482413708454266402944001503253868800523655917597540959154511233954328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58708482413708454266402944001503253868800523655917597540959154511233954328125 + (20427388825629255685352396009569037242475892487201113596920163903903119367 : Int) * 5) * (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) = (11762123871567320108965941196310219811002580623670720621788751066150693984992 : Int) * 5 * 58708482413708454266402944001503253868800523655917597540959154511233954328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH3)) = N3.frac (11762123871567320108965941196310219811002580623670720621788751066150693984992) (58708482413708454266402944001503253868800523655917597540959154511233954328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11762123871567320108965941196310219811002580623670720621788751066150693984992 : Int) * 58708482413708454266402944001503253868800523655917597540959154511233954328125 = (11762123871567320108965941196310219811002580623670720621788751066150693984992 : Int) * 58708482413708454266402944001503253868800523655917597540959154511233954328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH3)) = q11EdgeS004G012082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 2 3 q11EdgeS004G012082P01LogH3 q11EdgeS004G012082P01LogH2 q11EdgeS004G012082P01LogH3_exact hBridge32
theorem q11EdgeS004G012082P01LogH1_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 1 5 = q11EdgeS004G012082P01LogH1 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH1 = N3.frac (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623) (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P01LogH2 = N3.frac (11762123871567320108965941196310219811002580623670720621788751066150693984992) (58708482413708454266402944001503253868800523655917597540959154511233954328125) := rfl
  have hInt19 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58708482413708454266402944001503253868800523655917597540959154511233954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10676868640221377350969 : Int) * (11762123871567320108965941196310219811002580623670720621788751066150693984992 : Int) * (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) = (125582651506736375544716652090841994099483163278843413831468688991129784375945130569038491202657248 : Int) * 4391934688601507895463225 * 58708482413708454266402944001503253868800523655917597540959154511233954328125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH2) = N3.frac (125582651506736375544716652090841994099483163278843413831468688991129784375945130569038491202657248) (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 + (125582651506736375544716652090841994099483163278843413831468688991129784375945130569038491202657248 : Int) * 3) * (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) = (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623 : Int) * 3 * 257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH2)) = N3.frac (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623) (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623 : Int) * 257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 = (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623 : Int) * 257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH2)) = q11EdgeS004G012082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 1 4 q11EdgeS004G012082P01LogH2 q11EdgeS004G012082P01LogH1 q11EdgeS004G012082P01LogH2_exact hBridge32
theorem q11EdgeS004G012082P01LogH0_exact : hsum (q11EdgeS004G012082P01LogY ^ 2) 0 6 = q11EdgeS004G012082P01LogH0 := by
  have hBridge1 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt2 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge6 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge8 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P01LogH0 = N3.frac (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812) (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P01LogH1 = N3.frac (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623) (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125) := rfl
  have hInt19 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10676868640221377350969 : Int) * (86073522794145983946873453645791364529751757697398252427933412838948475160723550320203357338042891623 : Int) * (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) = (918995696274197160049054480306072332328488396259482283444827695774248216532758101381804060468483419513403445514400501032687 : Int) * 4391934688601507895463225 * 257843820427917742713986210981101567606956823602358227042305832449872036129042815568902956540520703125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH1) = N3.frac (918995696274197160049054480306072332328488396259482283444827695774248216532758101381804060468483419513403445514400501032687) (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 + (918995696274197160049054480306072332328488396259482283444827695774248216532758101381804060468483419513403445514400501032687 : Int) * 1) * (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) = (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812 : Int) * 1 * 1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH1)) = N3.frac (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812) (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812 : Int) * 1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 = (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812 : Int) * 1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P01LogY ^ 2) * q11EdgeS004G012082P01LogH1)) = q11EdgeS004G012082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 0 5 q11EdgeS004G012082P01LogH1 q11EdgeS004G012082P01LogH0 q11EdgeS004G012082P01LogH1_exact hBridge32
theorem q11EdgeS004G012082P01LogP0_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P01LogP0 := by
  have hBridge1 : q11EdgeS004G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P01LogP1_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P01LogP1 := by
  have hBridge1 : q11EdgeS004G012082P01LogP1 = N3.frac (10676868640221377350969) (4391934688601507895463225) := rfl
  have hBridge2 : q11EdgeS004G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt4 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge8 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge10 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10676868640221377350969 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 1 * 4391934688601507895463225 := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogP0 * (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10676868640221377350969 : Int) * 4391934688601507895463225 = (10676868640221377350969 : Int) * 4391934688601507895463225 := rfl
  have hBridge19 : (q11EdgeS004G012082P01LogP0 * (q11EdgeS004G012082P01LogY ^ 2)) = q11EdgeS004G012082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 0 q11EdgeS004G012082P01LogP0 q11EdgeS004G012082P01LogP1 q11EdgeS004G012082P01LogP0_exact hBridge19
theorem q11EdgeS004G012082P01LogP2_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P01LogP2 := by
  have hBridge1 : q11EdgeS004G012082P01LogP2 = N3.frac (113995523960542683392383387355842051805238961) (19289090308941224126743443160002198014537327400625) := rfl
  have hBridge2 : q11EdgeS004G012082P01LogP1 = N3.frac (10676868640221377350969) (4391934688601507895463225) := rfl
  have hBridge3 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt4 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge8 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge10 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge9.trans hBridge8
  have hInt11 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19289090308941224126743443160002198014537327400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10676868640221377350969 : Int) * (10676868640221377350969 : Int) * (19289090308941224126743443160002198014537327400625 : Int) = (113995523960542683392383387355842051805238961 : Int) * 4391934688601507895463225 * 4391934688601507895463225 := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogP1 * (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (113995523960542683392383387355842051805238961) (19289090308941224126743443160002198014537327400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19289090308941224126743443160002198014537327400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19289090308941224126743443160002198014537327400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113995523960542683392383387355842051805238961 : Int) * 19289090308941224126743443160002198014537327400625 = (113995523960542683392383387355842051805238961 : Int) * 19289090308941224126743443160002198014537327400625 := rfl
  have hBridge19 : (q11EdgeS004G012082P01LogP1 * (q11EdgeS004G012082P01LogY ^ 2)) = q11EdgeS004G012082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 1 q11EdgeS004G012082P01LogP1 q11EdgeS004G012082P01LogP2 q11EdgeS004G012082P01LogP1_exact hBridge19
theorem q11EdgeS004G012082P01LogP3_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P01LogP3 := by
  have hBridge1 : q11EdgeS004G012082P01LogP3 = N3.frac (1217115234899922800810295109845623228396690573202100505502209903209) (84716424839406138912558360752529947862627018262507355758959818919529515625) := rfl
  have hBridge2 : q11EdgeS004G012082P01LogP2 = N3.frac (113995523960542683392383387355842051805238961) (19289090308941224126743443160002198014537327400625) := rfl
  have hBridge3 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt4 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge8 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge10 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge9.trans hBridge8
  have hInt11 : (19289090308941224126743443160002198014537327400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84716424839406138912558360752529947862627018262507355758959818919529515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113995523960542683392383387355842051805238961 : Int) * (10676868640221377350969 : Int) * (84716424839406138912558360752529947862627018262507355758959818919529515625 : Int) = (1217115234899922800810295109845623228396690573202100505502209903209 : Int) * 19289090308941224126743443160002198014537327400625 * 4391934688601507895463225 := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogP2 * (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (1217115234899922800810295109845623228396690573202100505502209903209) (84716424839406138912558360752529947862627018262507355758959818919529515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84716424839406138912558360752529947862627018262507355758959818919529515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84716424839406138912558360752529947862627018262507355758959818919529515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1217115234899922800810295109845623228396690573202100505502209903209 : Int) * 84716424839406138912558360752529947862627018262507355758959818919529515625 = (1217115234899922800810295109845623228396690573202100505502209903209 : Int) * 84716424839406138912558360752529947862627018262507355758959818919529515625 := rfl
  have hBridge19 : (q11EdgeS004G012082P01LogP2 * (q11EdgeS004G012082P01LogY ^ 2)) = q11EdgeS004G012082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 2 q11EdgeS004G012082P01LogP2 q11EdgeS004G012082P01LogP3 q11EdgeS004G012082P01LogP2_exact hBridge19
theorem q11EdgeS004G012082P01LogP4_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P01LogP4 := by
  have hBridge1 : q11EdgeS004G012082P01LogP4 = N3.frac (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521) (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625) := rfl
  have hBridge2 : q11EdgeS004G012082P01LogP3 = N3.frac (1217115234899922800810295109845623228396690573202100505502209903209) (84716424839406138912558360752529947862627018262507355758959818919529515625) := rfl
  have hBridge3 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt4 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge8 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge10 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge9.trans hBridge8
  have hInt11 : (84716424839406138912558360752529947862627018262507355758959818919529515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1217115234899922800810295109845623228396690573202100505502209903209 : Int) * (10676868640221377350969 : Int) * (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 : Int) = (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521 : Int) * 84716424839406138912558360752529947862627018262507355758959818919529515625 * 4391934688601507895463225 := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogP3 * (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521) (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521 : Int) * 372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 = (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521 : Int) * 372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 := rfl
  have hBridge19 : (q11EdgeS004G012082P01LogP3 * (q11EdgeS004G012082P01LogY ^ 2)) = q11EdgeS004G012082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 3 q11EdgeS004G012082P01LogP3 q11EdgeS004G012082P01LogP4 q11EdgeS004G012082P01LogP3_exact hBridge19
theorem q11EdgeS004G012082P01LogP5_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P01LogP5 := by
  have hBridge1 : q11EdgeS004G012082P01LogP5 = N3.frac (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849) (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625) := rfl
  have hBridge2 : q11EdgeS004G012082P01LogP4 = N3.frac (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521) (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625) := rfl
  have hBridge3 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt4 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge8 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge10 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge9.trans hBridge8
  have hInt11 : (372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12994979483038661036918563534922076066644942001646444285506547556044182503107806312359521 : Int) * (10676868640221377350969 : Int) * (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 : Int) = (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849 : Int) * 372069004946490249226531328977058539115377811836014757636804953030118378252587035452962419250390625 * 4391934688601507895463225 := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogP4 * (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849) (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849 : Int) * 1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 = (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849 : Int) * 1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 := rfl
  have hBridge19 : (q11EdgeS004G012082P01LogP4 * (q11EdgeS004G012082P01LogY ^ 2)) = q11EdgeS004G012082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 4 q11EdgeS004G012082P01LogP4 q11EdgeS004G012082P01LogP5 q11EdgeS004G012082P01LogP4_exact hBridge19
theorem q11EdgeS004G012082P01LogP6_exact : (q11EdgeS004G012082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P01LogP6 := by
  have hBridge1 : q11EdgeS004G012082P01LogP6 = N3.frac (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681) (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625) := rfl
  have hBridge2 : q11EdgeS004G012082P01LogP5 = N3.frac (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849) (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625) := rfl
  have hBridge3 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hInt4 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge8 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge10 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge9.trans hBridge8
  have hInt11 : (1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138745688922775686066517297086822805105597700993469521719239198388240262040130321942886599941576327322925725849 : Int) * (10676868640221377350969 : Int) * (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 : Int) = (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681 : Int) * 1634102769377936553564227715919697137689935606048594193253904787645975272122871178415855433231845969302608459428746572265625 * 4391934688601507895463225 := rfl
  have hBridge15 : (q11EdgeS004G012082P01LogP5 * (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681) (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681 : Int) * 7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 = (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681 : Int) * 7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 := rfl
  have hBridge19 : (q11EdgeS004G012082P01LogP5 * (q11EdgeS004G012082P01LogY ^ 2)) = q11EdgeS004G012082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01LogY ^ 2) 5 q11EdgeS004G012082P01LogP5 q11EdgeS004G012082P01LogP6 q11EdgeS004G012082P01LogP5_exact hBridge19
def q11EdgeS004G012082P01LogPositive : QI := ⟨((176966897281 : Rat) / 137438953472), ((707867589125 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082P01LogPositive_exact : logPos q11EdgeS004G012082P01LogArgument q11EdgeS004G012082P01LogK = q11EdgeS004G012082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P01LogArgument q11EdgeS004G012082P01LogK q11EdgeS004G012082P01LogDown q11EdgeS004G012082P01LogUp q11EdgeS004G012082P01LogY q11EdgeS004G012082P01LogH0 q11EdgeS004G012082P01LogP6 q11EdgeS004G012082P01LogPositive
    q11EdgeS004G012082P01LogDown_exact q11EdgeS004G012082P01LogUp_exact q11EdgeS004G012082P01LogY_exact q11EdgeS004G012082P01LogH0_exact q11EdgeS004G012082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P01LogDown = N3.frac (996182693589) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P01LogUp = N3.frac (498091346795) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082P01LogY = N3.frac (-103328934187) (2095694321365) := rfl
  have hBridge7 : q11EdgeS004G012082P01LogH0 = N3.frac (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812) (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125) := rfl
  have hBridge8 : q11EdgeS004G012082P01LogP6 = N3.frac (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681) (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (996182693589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996182693588 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2095694321365 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095694321364 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-103328934187 : Int) * 1 < (0 : Int) * 2095694321365 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103328934186 rfl
  have hBridge16 : q11EdgeS004G012082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082P01LogY) = N3.frac (103328934187) (2095694321365) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-103328934187) (2095694321365))
  have hInt18 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-103328934187 : Int) * (1133352214875184228780058861612656188751453863387935258208400845534435111797682484743569619290137740146221065829635775081110812 : Int) * (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) = (-117108076421528593595115053409560292013757225950578851145232702498742798509164720725190936763083288209733784267863429557536833680002129844 : Int) * 2095694321365 * 1132433219178910031620009807132350116419125374991675775924956017838660863581149726642187815229669256726707662384121374580078125 := rfl
  have hBridge22 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0) = N3.frac (-117108076421528593595115053409560292013757225950578851145232702498742798509164720725190936763083288209733784267863429557536833680002129844) (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-117108076421528593595115053409560292013757225950578851145232702498742798509164720725190936763083288209733784267863429557536833680002129844 : Int) * (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) = (-234216152843057187190230106819120584027514451901157702290465404997485597018329441450381873526166576419467568535726859115073667360004259688 : Int) * 1 * 2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) = N3.frac (-234216152843057187190230106819120584027514451901157702290465404997485597018329441450381873526166576419467568535726859115073667360004259688) (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15040531231716869369201674137589846954008783554609097066759098059399754786955419715145574408097014567983666048243061310867643449410807349916098231942911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103328934187 : Int) * (1481369495025494257390176491875868927825486795584246568599294704216785582862905539477064268235691490168754272875294827971193148497681 : Int) * (15040531231716869369201674137589846954008783554609097066759098059399754786955419715145574408097014567983666048243061310867643449410807349916098231942911376953125 : Int) = (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * 2095694321365 * 7176872637570749449241052072601795702203044774727423486673459610316872175744069963054019685718419896742394610865621216664876244290842605547119140625 := rfl
  have hBridge32 : ((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) = N3.frac (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347) (15040531231716869369201674137589846954008783554609097066759098059399754786955419715145574408097014567983666048243061310867643449410807349916098231942911376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2095694321365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-103328934187 : Int) * (-103328934187 : Int) * (4391934688601507895463225 : Int) = (10676868640221377350969 : Int) * 2095694321365 * 2095694321365 := rfl
  have hBridge37 : (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) = N3.frac (10676868640221377350969) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082P01LogY ^ 2) = (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogY) := pow_two q11EdgeS004G012082P01LogY
  have hBridge39 : (q11EdgeS004G012082P01LogY ^ 2) = N3.frac (10676868640221377350969) (4391934688601507895463225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4391934688601507895463225 - (10676868640221377350969 : Int) * 1) * (4391934688601507895463225 : Int) = (4381257819961286518112256 : Int) * 1 * 4391934688601507895463225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2)) = N3.frac (4381257819961286518112256) (4391934688601507895463225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15040531231716869369201674137589846954008783554609097066759098059399754786955419715145574408097014567983666048243061310867643449410807349916098231942911376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4391934688601507895463225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15003967442037355209562156889051891728114203300692176928794577267606681474450094071151043792114438033144016598393178667100784766208685769998167598694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4381257819961286518112256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * 4391934688601507895463225 * (15003967442037355209562156889051891728114203300692176928794577267606681474450094071151043792114438033144016598393178667100784766208685769998167598694400000000000 : Int) = (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * 15040531231716869369201674137589846954008783554609097066759098059399754786955419715145574408097014567983666048243061310867643449410807349916098231942911376953125 * (4381257819961286518112256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))) = N3.frac (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347) (15003967442037355209562156889051891728114203300692176928794577267606681474450094071151043792114438033144016598393178667100784766208685769998167598694400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15003967442037355209562156889051891728114203300692176928794577267606681474450094071151043792114438033144016598393178667100784766208685769998167598694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * (7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 : Int) = (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * 1 * 15003967442037355209562156889051891728114203300692176928794577267606681474450094071151043792114438033144016598393178667100784766208685769998167598694400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2)))) = N3.frac (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347) (7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G012082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498091346795 : Int) * 1099511627776 - (996182693589 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082P01LogUp - q11EdgeS004G012082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996182693589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (996182693589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (996182693589 : Int) = (1 : Int) * 1099511627776 * (996182693589 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082P01LogUp - q11EdgeS004G012082P01LogDown) / q11EdgeS004G012082P01LogDown) = N3.frac (1) (996182693589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (346591647911062905340885824137098698919438096245989287055154734881714342059797173043589111597843518565626783422882427210028128099420641286957671529840640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-234216152843057187190230106819120584027514451901157702290465404997485597018329441450381873526166576419467568535726859115073667360004259688 : Int) * 7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 - (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * 2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625) * (346591647911062905340885824137098698919438096245989287055154734881714342059797173043589111597843518565626783422882427210028128099420641286957671529840640000000000 : Int) = (-34205378373496414114873318495518131352623217266938787900887615740908475951710509734774312503386606281583066790901920818255915308080556171021176982971210417744569 : Int) * 2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 * 7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) = N3.frac (-34205378373496414114873318495518131352623217266938787900887615740908475951710509734774312503386606281583066790901920818255915308080556171021176982971210417744569) (346591647911062905340885824137098698919438096245989287055154734881714342059797173043589111597843518565626783422882427210028128099420641286957671529840640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (346591647911062905340885824137098698919438096245989287055154734881714342059797173043589111597843518565626783422882427210028128099420641286957671529840640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34205378373496414114873318495518131352623217266938787900887615740908475951710509734774312503386606281583066790901920818255915308080556171021176982971210417744569 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 346591647911062905340885824137098698919438096245989287055154734881714342059797173043589111597843518565626783422882427210028128099420641286957671529840640000000000) * (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 : Int) = (21790657653167021886046223504228527882683860640539019046902841656427689702793231167951988155001135015245795775368028783918618566492488211937411663344902219519666446630987 : Int) * 346591647911062905340885824137098698919438096245989287055154734881714342059797173043589111597843518565626783422882427210028128099420641286957671529840640000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogK : Rat) * L2.lo)) = N3.frac (21790657653167021886046223504228527882683860640539019046902841656427689702793231167951988155001135015245795775368028783918618566492488211937411663344902219519666446630987) (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-234216152843057187190230106819120584027514451901157702290465404997485597018329441450381873526166576419467568535726859115073667360004259688 : Int) * 7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 + (153068331058118720009015985109356200616717978122162135900777103266633868872331601532223304168495080592083167785706378537656903572982197971120347 : Int) * 2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625) * (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 : Int) = (-171026891867481999856797643626742012597730965812129254580732186265635593599530839489024143499733123520748808109782370548856059544055896457616434197080589431122531 : Int) * 2373233866758328161236287144312875013966557696650031107751160506971865212563082419981855053616613724589281575790836782052387788020556640625 * 7501983721018677604781078444525945864057101650346088464397288633803340737225047035575521896057219016572008299196589333550392383104342884999083799347200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) = N3.frac (-171026891867481999856797643626742012597730965812129254580732186265635593599530839489024143499733123520748808109782370548856059544055896457616434197080589431122531) (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996182693589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-171026891867481999856797643626742012597730965812129254580732186265635593599530839489024143499733123520748808109782370548856059544055896457616434197080589431122531 : Int) * 996182693589 + (1 : Int) * 1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000) * (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 : Int) = (-171026891865742401035509256898098485222662971260368715522418121648645916973015052211357408168614257708491411635008915120562600034229526698340390020491789431122531 : Int) * 1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 * 996182693589 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogUp - q11EdgeS004G012082P01LogDown) / q11EdgeS004G012082P01LogDown)) = N3.frac (-171026891865742401035509256898098485222662971260368715522418121648645916973015052211357408168614257708491411635008915120562600034229526698340390020491789431122531) (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-171026891865742401035509256898098485222662971260368715522418121648645916973015052211357408168614257708491411635008915120562600034229526698340390020491789431122531 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000) * (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 : Int) = (21790657653184010846420474012613320857233293973700114857168606676138200988497225736422020359775712607334270515948879605758201030754227259094304008807387269035973973147573 : Int) * 1732958239555314526704429120685493494597190481229946435275773674408571710298985865217945557989217592828133917114412136050140640497103206434788357649203200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogUp - q11EdgeS004G012082P01LogDown) / q11EdgeS004G012082P01LogDown)) + ((q11EdgeS004G012082P01LogK : Rat) * L2.hi)) = N3.frac (21790657653184010846420474012613320857233293973700114857168606676138200988497225736422020359775712607334270515948879605758201030754227259094304008807387269035973973147573) (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415735178248 : Int) * 16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 ≤ (21790657653167021886046223504228527882683860640539019046902841656427689702793231167951988155001135015245795775368028783918618566492488211937411663344902219519666446630987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8229200142194563404407045356658098122769115632102556379910466294475395390869840635761248273701021207682529527513650671910474221222554387089798709959735579806347571494912 rfl
  have hInt115 : (21790657653167021886046223504228527882683860640539019046902841656427689702793231167951988155001135015245795775368028783918618566492488211937411663344902219519666446630987 : Int) * 1099511627776 < ((1415735178248 : Int)+1) * 16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8694220165962805020440895275036174285406572661158639277079510994670812717518693204257751316037431847279715756806780344204180471131969113249931345208264420193652428505087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogK : Rat) * L2.lo))) = N3.frac (1415735178248) 1099511627776 := root129_rdn_cert (1415735178248 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415735178250 : Int)-1) * 16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 < (21790657653184010846420474012613320857233293973700114857168606676138200988497225736422020359775712607334270515948879605758201030754227259094304008807387269035973973147573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9985339309351333609718364736580210036943201320046308710745477046946853366429102142580216103975969577830895099059905684405865384881958503801532990530985517058103493787647 rfl
  have hInt119 : (21790657653184010846420474012613320857233293973700114857168606676138200988497225736422020359775712607334270515948879605758201030754227259094304008807387269035973973147573 : Int) * 1099511627776 ≤ (1415735178250 : Int) * 16923420308157368424847940631694272408175688293261195656989977289146208108388533840018999589738453054962245284320431016114654692354523500339730055168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6938080998806034815129575895114062371232486973214886946244500242199354741959431697438783485762483477131350185260525331708789307472564996538197064637014482941896506212352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogUp - q11EdgeS004G012082P01LogDown) / q11EdgeS004G012082P01LogDown)) + ((q11EdgeS004G012082P01LogK : Rat) * L2.hi))) = N3.frac (1415735178250) 1099511627776 := root129_rup_cert (1415735178250 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082P01LogPositive.lo = N3.frac (176966897281) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G012082P01LogPositive.hi = N3.frac (707867589125) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415735178248 : Int) * 137438953472 = (176966897281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogK : Rat) * L2.lo))) = q11EdgeS004G012082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415735178250 : Int) * 549755813888 = (707867589125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082P01LogY * q11EdgeS004G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P01LogY) * q11EdgeS004G012082P01LogP6) / ((1 : Rat) - (q11EdgeS004G012082P01LogY ^ 2))))) + ((q11EdgeS004G012082P01LogUp - q11EdgeS004G012082P01LogDown) / q11EdgeS004G012082P01LogDown)) + ((q11EdgeS004G012082P01LogK : Rat) * L2.hi))) = q11EdgeS004G012082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082P01LogValue : QI := ⟨((176966897281 : Rat) / 137438953472), ((707867589125 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082P01LogValue_exact : logI q11EdgeS004G012082P01LogArgument = q11EdgeS004G012082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P01LogArgument q11EdgeS004G012082P01LogK q11EdgeS004G012082P01LogPositive q11EdgeS004G012082P01LogValue q11EdgeS004G012082P01LogK_exact q11EdgeS004G012082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P01LogArgument = N3.frac (27978052134528265725078617737213770443756129) (7720018085633314686361760772720429006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7720018085633314686361760772720429006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7720018085633314686361760772720429006249999 rfl
  have hInt7 : (0 : Int) * 7720018085633314686361760772720429006250000 < (27978052134528265725078617737213770443756129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27978052134528265725078617737213770443756128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P01LogPositive.lo = N3.frac (176966897281) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G012082P01LogPositive.hi = N3.frac (707867589125) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G012082P01LogValue.lo = N3.frac (176966897281) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G012082P01LogValue.hi = N3.frac (707867589125) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176966897281 : Int) * 137438953472 = (176966897281 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G012082P01LogPositive.lo = q11EdgeS004G012082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (707867589125 : Int) * 549755813888 = (707867589125 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G012082P01LogPositive.hi = q11EdgeS004G012082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P01AtanMagnitude : Rat := ((4932235974043288908623 : Rat) / 1910785291675000000000)
def q11EdgeS004G012082P01AtanReduced : Rat := ((1910785291675000000000 : Rat) / 4932235974043288908623)
def q11EdgeS004G012082P01AtanRatio : Rat := ((-1110665390693288908623 : Rat) / 11775257239761577817246)
def q11EdgeS004G012082P01AtanDown : Rat := ((-3240878009 : Rat) / 34359738368)
def q11EdgeS004G012082P01AtanUp : Rat := ((-103708096287 : Rat) / 1099511627776)
def q11EdgeS004G012082P01AtanIndex : Nat := 2
theorem q11EdgeS004G012082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P01AtanArgument = q11EdgeS004G012082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P01AtanArgument = N3.frac (4932235974043288908623) (1910785291675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1910785291675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910785291674999999999 rfl
  have hInt5 : (0 : Int) * 1910785291675000000000 ≤ (4932235974043288908623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932235974043288908623 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P01AtanMagnitude = N3.frac (4932235974043288908623) (1910785291675000000000) := rfl
  have hInt8 : (1910785291675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1910785291675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4932235974043288908623 : Int) * 1910785291675000000000 = (4932235974043288908623 : Int) * 1910785291675000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P01AtanArgument = q11EdgeS004G012082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P01AtanMagnitude = q11EdgeS004G012082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P01AtanMagnitude = N3.frac (4932235974043288908623) (1910785291675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1910785291675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910785291674999999999 rfl
  have hInt5 : (1 : Int) * 1910785291675000000000 < (4932235974043288908623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3021450682368288908622 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1910785291675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1910785291675000000000 * (4932235974043288908623 : Int) = (1910785291675000000000 : Int) * 1 * (4932235974043288908623 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P01AtanMagnitude) = N3.frac (1910785291675000000000) (4932235974043288908623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P01AtanReduced = N3.frac (1910785291675000000000) (4932235974043288908623) := rfl
  have hInt14 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1910785291675000000000 : Int) * 4932235974043288908623 = (1910785291675000000000 : Int) * 4932235974043288908623 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P01AtanMagnitude) = q11EdgeS004G012082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P01AtanIndex_exact : atIdx q11EdgeS004G012082P01AtanReduced = q11EdgeS004G012082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P01AtanReduced = N3.frac (1910785291675000000000) (4932235974043288908623) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4932235974043288908623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4932235974043288908622 rfl
  have hInt12 : (1 : Int) * 4932235974043288908623 ≤ (1910785291675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10354046359356711091377 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4932235974043288908623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4932235974043288908622 rfl
  have hInt24 : (3 : Int) * 4932235974043288908623 ≤ (1910785291675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489574411270133274131 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4932235974043288908623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4932235974043288908622 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1910785291675000000000 : Int) * 8 < (5 : Int) * 4932235974043288908623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9374897536816444543114 rfl
  have hBridge37 : q11EdgeS004G012082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G012082P01AtanIndex]
theorem q11EdgeS004G012082P01AtanRatio_exact : (q11EdgeS004G012082P01AtanReduced - (q11EdgeS004G012082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P01AtanReduced * ((q11EdgeS004G012082P01AtanIndex : Rat) / 4)) = q11EdgeS004G012082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P01AtanReduced = N3.frac (1910785291675000000000) (4932235974043288908623) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G012082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9864471948086577817246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1910785291675000000000 : Int) * 2 - (1 : Int) * 4932235974043288908623) * (9864471948086577817246 : Int) = (-1110665390693288908623 : Int) * 4932235974043288908623 * 2 := rfl
  have hBridge16 : (q11EdgeS004G012082P01AtanReduced - ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1110665390693288908623) (9864471948086577817246) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1910785291675000000000 : Int) * (1 : Int) * (4932235974043288908623 : Int) = (955392645837500000000 : Int) * 4932235974043288908623 * 2 := rfl
  have hBridge22 : (q11EdgeS004G012082P01AtanReduced * ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (955392645837500000000) (4932235974043288908623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4932235974043288908623 + (955392645837500000000 : Int) * 1) * (4932235974043288908623 : Int) = (5887628619880788908623 : Int) * 1 * 4932235974043288908623 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P01AtanReduced * ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5887628619880788908623) (4932235974043288908623) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9864471948086577817246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4932235974043288908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11775257239761577817246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5887628619880788908623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1110665390693288908623 : Int) * 4932235974043288908623 * (11775257239761577817246 : Int) = (-1110665390693288908623 : Int) * 9864471948086577817246 * (5887628619880788908623 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P01AtanReduced - ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P01AtanReduced * ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1110665390693288908623) (11775257239761577817246) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P01AtanRatio = N3.frac (-1110665390693288908623) (11775257239761577817246) := rfl
  have hInt35 : (11775257239761577817246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11775257239761577817246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1110665390693288908623 : Int) * 11775257239761577817246 = (-1110665390693288908623 : Int) * 11775257239761577817246 := rfl
  have hBridge38 : ((q11EdgeS004G012082P01AtanReduced - ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P01AtanReduced * ((q11EdgeS004G012082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P01AtanDown_exact : rdn q11EdgeS004G012082P01AtanRatio = q11EdgeS004G012082P01AtanDown := by
  have hBridge1 : q11EdgeS004G012082P01AtanRatio = N3.frac (-1110665390693288908623) (11775257239761577817246) := rfl
  have hInt2 : 0 < (11775257239761577817246 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103708096288 : Int) * 11775257239761577817246 ≤ (-1110665390693288908623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1517725354631782270400 rfl
  have hInt4 : (-1110665390693288908623 : Int) * 1099511627776 < ((-103708096288 : Int)+1) * 11775257239761577817246 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10257531885129795546845 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P01AtanRatio) = N3.frac (-103708096288) 1099511627776 := root129_rdn_cert (-103708096288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103708096288 : Int) * 34359738368 = (-3240878009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P01AtanRatio) = q11EdgeS004G012082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P01AtanUp_exact : rup q11EdgeS004G012082P01AtanRatio = q11EdgeS004G012082P01AtanUp := by
  have hBridge1 : q11EdgeS004G012082P01AtanRatio = N3.frac (-1110665390693288908623) (11775257239761577817246) := rfl
  have hInt2 : 0 < (11775257239761577817246 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103708096287 : Int)-1) * 11775257239761577817246 < (-1110665390693288908623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1517725354631782270399 rfl
  have hInt4 : (-1110665390693288908623 : Int) * 1099511627776 ≤ (-103708096287 : Int) * 11775257239761577817246 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10257531885129795546846 rfl
  have hBridge5 : (rup q11EdgeS004G012082P01AtanRatio) = N3.frac (-103708096287) 1099511627776 := root129_rup_cert (-103708096287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P01AtanUp = N3.frac (-103708096287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103708096287 : Int) * 1099511627776 = (-103708096287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P01AtanRatio) = q11EdgeS004G012082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P01AtanH0 : Rat := ((7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS004G012082P01AtanH1 : Rat := ((2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS004G012082P01AtanH2 : Rat := ((1133137908575467828941504644133637605516680436914349733516944783637 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS004G012082P01AtanH3 : Rat := ((137038003590517559363522095884580276761843679 : Rat) / (693 * 2 ^ 140))
def q11EdgeS004G012082P01AtanH4 : Rat := ((12891978215468546100935 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G012082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P01AtanP1 : Rat := ((10503290269219804081 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G012082P01AtanP2 : Rat := ((110319106479487424491155889412024254561 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G012082P01AtanP3 : Rat := ((1158713597595023703582294808514689897422477788532490663441 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G012082P01AtanP4 : Rat := ((12170305254432484246121835498300683461406761526064880974704505804547729302721 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G012082P01AtanP5 : Rat := ((127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G012082P01AtanP6 : Rat := ((1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G012082P01AtanH6_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 6 0 = q11EdgeS004G012082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P01AtanH5_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 5 1 = q11EdgeS004G012082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10503290269219804081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH6)) = q11EdgeS004G012082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P01AtanDown ^ 2) 5 0 q11EdgeS004G012082P01AtanH6 q11EdgeS004G012082P01AtanH5 q11EdgeS004G012082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1829a20275d3682c : q11EdgeS004G012082P01AtanH4 = N3.frac (12891978215468546100935) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanH4_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 4 2 = q11EdgeS004G012082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH4 = N3.frac (12891978215468546100935) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_1829a20275d3682c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10503290269219804081 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-10503290269219804081 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH5) = N3.frac (-10503290269219804081) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-10503290269219804081 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12891978215468546100935 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH5)) = N3.frac (12891978215468546100935) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12891978215468546100935 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12891978215468546100935 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH5)) = q11EdgeS004G012082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P01AtanDown ^ 2) 4 1 q11EdgeS004G012082P01AtanH5 q11EdgeS004G012082P01AtanH4 q11EdgeS004G012082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92b1d7fb544f12e8 : q11EdgeS004G012082P01AtanH3 = N3.frac (137038003590517559363522095884580276761843679) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanH3_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 3 3 = q11EdgeS004G012082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH3 = N3.frac (137038003590517559363522095884580276761843679) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_92b1d7fb544f12e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P01AtanH4 = N3.frac (12891978215468546100935) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_1829a20275d3682c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10503290269219804081 : Int) * (12891978215468546100935 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-135408189341524474961451561061637150915735 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH4) = N3.frac (-135408189341524474961451561061637150915735) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-135408189341524474961451561061637150915735 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137038003590517559363522095884580276761843679 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH4)) = N3.frac (137038003590517559363522095884580276761843679) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137038003590517559363522095884580276761843679 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137038003590517559363522095884580276761843679 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH4)) = q11EdgeS004G012082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P01AtanDown ^ 2) 3 2 q11EdgeS004G012082P01AtanH4 q11EdgeS004G012082P01AtanH3 q11EdgeS004G012082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39f4ed5ab77a1358 : q11EdgeS004G012082P01AtanH2 = N3.frac (1133137908575467828941504644133637605516680436914349733516944783637) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanH2_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 2 4 = q11EdgeS004G012082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH2 = N3.frac (1133137908575467828941504644133637605516680436914349733516944783637) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_39f4ed5ab77a1358
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P01AtanH3 = N3.frac (137038003590517559363522095884580276761843679) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_92b1d7fb544f12e8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10503290269219804081 : Int) * (137038003590517559363522095884580276761843679 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-1439349929625591654377799875721258887271103593944222356728253999 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH3) = N3.frac (-1439349929625591654377799875721258887271103593944222356728253999) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-1439349929625591654377799875721258887271103593944222356728253999 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1133137908575467828941504644133637605516680436914349733516944783637 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH3)) = N3.frac (1133137908575467828941504644133637605516680436914349733516944783637) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1133137908575467828941504644133637605516680436914349733516944783637 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1133137908575467828941504644133637605516680436914349733516944783637 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH3)) = q11EdgeS004G012082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P01AtanDown ^ 2) 2 3 q11EdgeS004G012082P01AtanH3 q11EdgeS004G012082P01AtanH2 q11EdgeS004G012082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22687352cb8113db : q11EdgeS004G012082P01AtanH1 = N3.frac (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanH1_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 1 5 = q11EdgeS004G012082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH1 = N3.frac (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_22687352cb8113db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P01AtanH2 = N3.frac (1133137908575467828941504644133637605516680436914349733516944783637) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_39f4ed5ab77a1358
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10503290269219804081 : Int) * (1133137908575467828941504644133637605516680436914349733516944783637 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-11901676368824791236484555024232696428656836605292792416117906411473099474448074622597 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH2) = N3.frac (-11901676368824791236484555024232696428656836605292792416117906411473099474448074622597) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-11901676368824791236484555024232696428656836605292792416117906411473099474448074622597 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH2)) = N3.frac (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH2)) = q11EdgeS004G012082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P01AtanDown ^ 2) 1 4 q11EdgeS004G012082P01AtanH2 q11EdgeS004G012082P01AtanH1 q11EdgeS004G012082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d6782eb2431dc090 : q11EdgeS004G012082P01AtanH0 = N3.frac (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanH0_exact : hsum (-q11EdgeS004G012082P01AtanDown ^ 2) 0 6 = q11EdgeS004G012082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge8 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (-10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P01AtanH0 = N3.frac (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d6782eb2431dc090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P01AtanH1 = N3.frac (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_22687352cb8113db
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10503290269219804081 : Int) * (2231880894151892285675493947356931640743323062499928354629725426836961349937567740770683 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-23442092877603165780912098627306349783237401787352184583018478488393756489056590035520575799019073208557323 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH1) = N3.frac (-23442092877603165780912098627306349783237401787352184583018478488393756489056590035520575799019073208557323) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-23442092877603165780912098627306349783237401787352184583018478488393756489056590035520575799019073208557323 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH1)) = N3.frac (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P01AtanDown ^ 2)) * q11EdgeS004G012082P01AtanH1)) = q11EdgeS004G012082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P01AtanDown ^ 2) 0 5 q11EdgeS004G012082P01AtanH1 q11EdgeS004G012082P01AtanH0 q11EdgeS004G012082P01AtanH1_exact hBridge33
theorem q11EdgeS004G012082P01AtanP0_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_471f7656edda0096 : q11EdgeS004G012082P01AtanP1 = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanP1_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP1 = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_471f7656edda0096
  have hBridge2 : q11EdgeS004G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge10 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10503290269219804081 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01AtanP0 * (q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10503290269219804081 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (10503290269219804081 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P01AtanP0 * (q11EdgeS004G012082P01AtanDown ^ 2)) = q11EdgeS004G012082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01AtanDown ^ 2) 0 q11EdgeS004G012082P01AtanP0 q11EdgeS004G012082P01AtanP1 q11EdgeS004G012082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d177672abc8f9a99 : q11EdgeS004G012082P01AtanP2 = N3.frac (110319106479487424491155889412024254561) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanP2_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP2 = N3.frac (110319106479487424491155889412024254561) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_d177672abc8f9a99
  have hBridge2 : q11EdgeS004G012082P01AtanP1 = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_471f7656edda0096
  have hBridge3 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge10 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10503290269219804081 : Int) * (10503290269219804081 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (110319106479487424491155889412024254561 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01AtanP1 * (q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (110319106479487424491155889412024254561) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110319106479487424491155889412024254561 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (110319106479487424491155889412024254561 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P01AtanP1 * (q11EdgeS004G012082P01AtanDown ^ 2)) = q11EdgeS004G012082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01AtanDown ^ 2) 1 q11EdgeS004G012082P01AtanP1 q11EdgeS004G012082P01AtanP2 q11EdgeS004G012082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4427902df500c69 : q11EdgeS004G012082P01AtanP3 = N3.frac (1158713597595023703582294808514689897422477788532490663441) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanP3_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP3 = N3.frac (1158713597595023703582294808514689897422477788532490663441) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e4427902df500c69
  have hBridge2 : q11EdgeS004G012082P01AtanP2 = N3.frac (110319106479487424491155889412024254561) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_d177672abc8f9a99
  have hBridge3 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge10 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110319106479487424491155889412024254561 : Int) * (10503290269219804081 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (1158713597595023703582294808514689897422477788532490663441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01AtanP2 * (q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (1158713597595023703582294808514689897422477788532490663441) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1158713597595023703582294808514689897422477788532490663441 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (1158713597595023703582294808514689897422477788532490663441 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P01AtanP2 * (q11EdgeS004G012082P01AtanDown ^ 2)) = q11EdgeS004G012082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01AtanDown ^ 2) 2 q11EdgeS004G012082P01AtanP2 q11EdgeS004G012082P01AtanP3 q11EdgeS004G012082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef9dbe0f809b85a3 : q11EdgeS004G012082P01AtanP4 = N3.frac (12170305254432484246121835498300683461406761526064880974704505804547729302721) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanP4_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP4 = N3.frac (12170305254432484246121835498300683461406761526064880974704505804547729302721) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_ef9dbe0f809b85a3
  have hBridge2 : q11EdgeS004G012082P01AtanP3 = N3.frac (1158713597595023703582294808514689897422477788532490663441) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e4427902df500c69
  have hBridge3 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge10 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1158713597595023703582294808514689897422477788532490663441 : Int) * (10503290269219804081 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (12170305254432484246121835498300683461406761526064880974704505804547729302721 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01AtanP3 * (q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (12170305254432484246121835498300683461406761526064880974704505804547729302721) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12170305254432484246121835498300683461406761526064880974704505804547729302721 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (12170305254432484246121835498300683461406761526064880974704505804547729302721 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P01AtanP3 * (q11EdgeS004G012082P01AtanDown ^ 2)) = q11EdgeS004G012082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01AtanDown ^ 2) 3 q11EdgeS004G012082P01AtanP3 q11EdgeS004G012082P01AtanP4 q11EdgeS004G012082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aaa19f2549e21c28 : q11EdgeS004G012082P01AtanP5 = N3.frac (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanP5_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP5 = N3.frac (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_aaa19f2549e21c28
  have hBridge2 : q11EdgeS004G012082P01AtanP4 = N3.frac (12170305254432484246121835498300683461406761526064880974704505804547729302721) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_ef9dbe0f809b85a3
  have hBridge3 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge10 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12170305254432484246121835498300683461406761526064880974704505804547729302721 : Int) * (10503290269219804081 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01AtanP4 * (q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P01AtanP4 * (q11EdgeS004G012082P01AtanDown ^ 2)) = q11EdgeS004G012082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01AtanDown ^ 2) 4 q11EdgeS004G012082P01AtanP4 q11EdgeS004G012082P01AtanP5 q11EdgeS004G012082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b4e3ed00d972859 : q11EdgeS004G012082P01AtanP6 = N3.frac (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanP6_exact : (q11EdgeS004G012082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P01AtanP6 = N3.frac (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7b4e3ed00d972859
  have hBridge2 : q11EdgeS004G012082P01AtanP5 = N3.frac (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_aaa19f2549e21c28
  have hBridge3 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3240878009 : Int) * (-3240878009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (10503290269219804081 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P01AtanDown ^ 2) = (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanDown) := pow_two q11EdgeS004G012082P01AtanDown
  have hBridge10 : (q11EdgeS004G012082P01AtanDown ^ 2) = N3.frac (10503290269219804081) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127828248752315363661727279153986122501980034177427266388679919676379489276243413781970360204401 : Int) * (10503290269219804081 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P01AtanP5 * (q11EdgeS004G012082P01AtanDown ^ 2)) = N3.frac (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P01AtanP5 * (q11EdgeS004G012082P01AtanDown ^ 2)) = q11EdgeS004G012082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P01AtanDown ^ 2) 5 q11EdgeS004G012082P01AtanP5 q11EdgeS004G012082P01AtanP6 q11EdgeS004G012082P01AtanP5_exact hBridge19
def q11EdgeS004G012082P01AtanSeries : QI := ⟨((-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881 : Rat) / (45045 * 2 ^ 455)), ((-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS004G012082P01AtanShifted : QI := ⟨((147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759 : Rat) / (4295825958251953125 * 2 ^ 455)), ((29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS004G012082P01AtanPositive : QI := ⟨((96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443 : Rat) / (859165191650390625 * 2 ^ 455)), ((480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G012082P01AtanValue : QI := ⟨((330181266391 : Rat) / 274877906944), ((660362532783 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a0f9c56230ff1d90 : q11EdgeS004G012082P01AtanSeries.lo = N3.frac (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_016322ffee58ff6a : q11EdgeS004G012082P01AtanSeries.hi = N3.frac (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanSeries_exact : atser q11EdgeS004G012082P01AtanRatio = q11EdgeS004G012082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P01AtanRatio q11EdgeS004G012082P01AtanDown q11EdgeS004G012082P01AtanUp q11EdgeS004G012082P01AtanH0 q11EdgeS004G012082P01AtanP6 q11EdgeS004G012082P01AtanSeries
    q11EdgeS004G012082P01AtanDown_exact q11EdgeS004G012082P01AtanUp_exact q11EdgeS004G012082P01AtanH0_exact q11EdgeS004G012082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P01AtanDown = N3.frac (-3240878009) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G012082P01AtanUp = N3.frac (-103708096287) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P01AtanH0 = N3.frac (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d6782eb2431dc090
  have hBridge7 : q11EdgeS004G012082P01AtanP6 = N3.frac (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7b4e3ed00d972859
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3240878009 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3240878008 rfl
  have hBridge11 : q11EdgeS004G012082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3240878009 : Int) * (7923530611527994621950582303594424900076860285680741909167726849987294009157543269927093710727566430703214837 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-25679196112539399658149910872463733313661118909628174048226361440642663083696126599972669040379177435352671370835819533 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanH0) = N3.frac (-25679196112539399658149910872463733313661118909628174048226361440642663083696126599972669040379177435352671370835819533) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082P01AtanDown) = N3.frac (3240878009) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3240878009) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3240878009 : Int) * (1342617201251602521110258414001755752503161203351360368608210563325524297413977711899123810679958603667836333960481 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) = N3.frac (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) / (13 : Rat)) = N3.frac (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-25679196112539399658149910872463733313661118909628174048226361440642663083696126599972669040379177435352671370835819533 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanH0) - (((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) / (13 : Rat))) = N3.frac (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-25679196112539399658149910872463733313661118909628174048226361440642663083696126599972669040379177435352671370835819533 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (4351258562041445886675194758245507905676741846923400918856483551523193603884135935710007984400957175657437515343702747962329 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-394116368843885713121943228118112348986710877181399906104613972847401942903598081413451300383493674564499733652790482201938313019176307282911 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanH0) + (((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) / (13 : Rat))) = N3.frac (-394116368843885713121943228118112348986710877181399906104613972847401942903598081413451300383493674564499733652790482201938313019176307282911) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103708096287 : Int) * 34359738368 - (-3240878009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G012082P01AtanUp - q11EdgeS004G012082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-394116368843885713121943228118112348986710877181399906104613972847401942903598081413451300383493674564499733652790482201938313019176307282911 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanH0) + (((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P01AtanUp - q11EdgeS004G012082P01AtanDown)) = N3.frac (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082P01AtanSeries.lo = N3.frac (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a0f9c56230ff1d90
  have hBridge53 : q11EdgeS004G012082P01AtanSeries.hi = N3.frac (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_016322ffee58ff6a
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanH0) - (((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) / (13 : Rat))) = q11EdgeS004G012082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082P01AtanDown * q11EdgeS004G012082P01AtanH0) + (((-q11EdgeS004G012082P01AtanDown) * q11EdgeS004G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P01AtanUp - q11EdgeS004G012082P01AtanDown)) = q11EdgeS004G012082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f3600b7316b9fc25 : q11EdgeS004G012082P01AtanShifted.lo = N3.frac (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e527437248befd1 : q11EdgeS004G012082P01AtanShifted.hi = N3.frac (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanShifted_exact : atanS q11EdgeS004G012082P01AtanReduced = q11EdgeS004G012082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P01AtanReduced q11EdgeS004G012082P01AtanRatio q11EdgeS004G012082P01AtanIndex q11EdgeS004G012082P01AtanSeries q11EdgeS004G012082P01AtanShifted
    q11EdgeS004G012082P01AtanIndex_exact q11EdgeS004G012082P01AtanRatio_exact q11EdgeS004G012082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P01AtanSeries.lo = N3.frac (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a0f9c56230ff1d90
  have hBridge9 : q11EdgeS004G012082P01AtanSeries.hi = N3.frac (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_016322ffee58ff6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-394116368843915867343778175338107008086385518551186245925613152015769618334610137145126217445528144919831632286017788243919644879219686222881 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G012082P01AtanSeries.lo) = N3.frac (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-394116368840074223059331164356219353780267847230798883519765838764499286265756723478572625878188631622514840852027634695292914340799960208351 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G012082P01AtanSeries.hi) = N3.frac (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P01AtanShifted.lo = N3.frac (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f3600b7316b9fc25
  have hBridge21 : q11EdgeS004G012082P01AtanShifted.hi = N3.frac (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5e527437248befd1
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G012082P01AtanSeries.lo) = q11EdgeS004G012082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G012082P01AtanSeries.hi) = q11EdgeS004G012082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_480ccc8cad67c721 : q11EdgeS004G012082P01AtanPositive.lo = N3.frac (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d8d91dafefa30e3 : q11EdgeS004G012082P01AtanPositive.hi = N3.frac (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P01AtanPositive_exact : atanP q11EdgeS004G012082P01AtanMagnitude = q11EdgeS004G012082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P01AtanMagnitude q11EdgeS004G012082P01AtanReduced q11EdgeS004G012082P01AtanShifted q11EdgeS004G012082P01AtanPositive
    q11EdgeS004G012082P01AtanReduced_exact q11EdgeS004G012082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P01AtanMagnitude = N3.frac (4932235974043288908623) (1910785291675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1910785291675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910785291674999999999 rfl
  have hInt7 : (1 : Int) * 1910785291675000000000 < (4932235974043288908623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3021450682368288908622 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P01AtanShifted.lo = N3.frac (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f3600b7316b9fc25
  have hBridge24 : q11EdgeS004G012082P01AtanShifted.hi = N3.frac (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5e527437248befd1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) - (29543450645225977285282724299302233595905555506029090503491211333850882478733728375903108591611227360016223040344553104931977171922565638611317977305101533 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P01AtanShifted.hi) = N3.frac (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (147717253225763518677329359733426537710346398158601977992973123199189596581738746612278704202527475214491323832613273893686608514432672315694142485031843759 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P01AtanShifted.lo) = N3.frac (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P01AtanPositive.lo = N3.frac (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_480ccc8cad67c721
  have hBridge46 : q11EdgeS004G012082P01AtanPositive.hi = N3.frac (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1d8d91dafefa30e3
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P01AtanShifted.hi) = q11EdgeS004G012082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P01AtanShifted.lo) = q11EdgeS004G012082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P01AtanValue_exact : atanI q11EdgeS004G012082P01AtanArgument = q11EdgeS004G012082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P01AtanArgument q11EdgeS004G012082P01AtanMagnitude q11EdgeS004G012082P01AtanPositive q11EdgeS004G012082P01AtanValue
    q11EdgeS004G012082P01AtanMagnitude_exact q11EdgeS004G012082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P01AtanArgument = N3.frac (4932235974043288908623) (1910785291675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1910785291675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910785291674999999999 rfl
  have hInt7 : (0 : Int) * 1910785291675000000000 ≤ (4932235974043288908623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932235974043288908623 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P01AtanPositive.lo = N3.frac (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_480ccc8cad67c721
  have hBridge10 : q11EdgeS004G012082P01AtanPositive.hi = N3.frac (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1d8d91dafefa30e3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1320725065564 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39353029975850381828793881968211312694237031399097218860701501343098054267990743555999085294587167034239254715439680275583243832151936808170242973020192768 rfl
  have hInt13 : (96014603859743669046812272408936283099056235183245332008683130594326505935863773986085846562440996100077660514847034273509173575645193901740497980070513443 : Int) * 1099511627776 < ((1320725065564 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40579710102019765595020304863612818775391325759497122021573220390524740490476076405495728864107852034814817027124431015959886368924594391829757026979807231 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P01AtanPositive.lo) = N3.frac (1320725065564) 1099511627776 := root129_rdn_cert (1320725065564 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1320725065566 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199927051847341385427728939524551123668315317955744686424980847936331104798220813137787524422670712028973011621630182132421355602660219749730105083010482175 rfl
  have hInt17 : (480073019299084712985143942309712799450057909958565737854639295370662204013305633241006641436695312585015464297312038475245497016970228168353515556873144401 : Int) * 1099511627776 ≤ (1320725065566 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 199736648542009351691341994634569533679826467837227017986392760731782868994113286669686546370804383316297347091190374325294295402722436250269894916989517824 rfl
  have hBridge18 : (rup q11EdgeS004G012082P01AtanPositive.hi) = N3.frac (1320725065566) 1099511627776 := root129_rup_cert (1320725065566 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P01AtanValue.lo = N3.frac (330181266391) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G012082P01AtanValue.hi = N3.frac (660362532783) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1320725065564 : Int) * 274877906944 = (330181266391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P01AtanPositive.lo) = q11EdgeS004G012082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1320725065566 : Int) * 549755813888 = (660362532783 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P01AtanPositive.hi) = q11EdgeS004G012082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P01 : EV := ⟨⟨((53261013707 : Rat) / 274877906944), ((13315253427 : Rat) / 68719476736)⟩, ⟨((176966897281 : Rat) / 274877906944), ((707867589125 : Rat) / 1099511627776)⟩, ⟨((330181266391 : Rat) / 274877906944), ((660362532783 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G012082P01AtU_exact : edge q11EdgeS004G012082P01U q11EdgeS004G012082Y = q11EdgeS004G012082P01 := by
  refine q11Edge082_exact q11EdgeS004G012082P01U q11EdgeS004G012082Y q11EdgeS004G012082P01LogArgument q11EdgeS004G012082P01AtanArgument q11EdgeS004G012082P01LogValue q11EdgeS004G012082P01AtanValue q11EdgeS004G012082P01
    q11EdgeS004G012082P01LogArgument_exact q11EdgeS004G012082P01AtanArgument_exact q11EdgeS004G012082P01LogValue_exact q11EdgeS004G012082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P01U = N3.frac (4932235974043288908623) (2778492052468985322500) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (2778492052468985322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2778492052468985322499 rfl
  have hInt18 : (0 : Int) * 2778492052468985322500 ≤ (4932235974043288908623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932235974043288908623 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P01LogValue.lo = N3.frac (176966897281) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G012082P01LogValue.hi = N3.frac (707867589125) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176966897281 : Int) * (274877906944 : Int) = (176966897281 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) = N3.frac (176966897281) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (707867589125 : Int) * (1099511627776 : Int) = (707867589125 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) = N3.frac (707867589125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P01AtanValue.lo = N3.frac (330181266391) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G012082P01AtanValue.hi = N3.frac (660362532783) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176966897281 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97911009663 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) - (1 : Rat)) = N3.frac (-97911009663) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4932235974043288908623 : Int) * (-97911009663 : Int) * (763746079843213312924256829440000 : Int) = (-482920204114748677512487277024049 : Int) * 2778492052468985322500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) - (1 : Rat))) = N3.frac (-482920204114748677512487277024049) (763746079843213312924256829440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (330181266391 : Int) * (2386706499510041602888302592 : Int) = (1971579710645461904984140625 : Int) * 1111396820987594129 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.lo) = N3.frac (1971579710645461904984140625) (2386706499510041602888302592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-482920204114748677512487277024049 : Int) * 2386706499510041602888302592 + (1971579710645461904984140625 : Int) * 763746079843213312924256829440000) * (763746079843213312924256829440000 : Int) = (147985303291799132082437722975951 : Int) * 763746079843213312924256829440000 * 2386706499510041602888302592 := rfl
  have hBridge57 : ((q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.lo)) = N3.frac (147985303291799132082437722975951) (763746079843213312924256829440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((707867589125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391644038651 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) - (1 : Rat)) = N3.frac (-391644038651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2778492052468985322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3054984319372853251697027317760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4932235974043288908623 : Int) * (-391644038651 : Int) * (3054984319372853251697027317760000 : Int) = (-1931680816454062474075905819187573 : Int) * 2778492052468985322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1931680816454062474075905819187573) (3054984319372853251697027317760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (660362532783 : Int) * (4773412999020083205776605184 : Int) = (3943159421296895014004765625 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.hi) = N3.frac (3943159421296895014004765625) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3054984319372853251697027317760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3054984319372853251697027317760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1931680816454062474075905819187573 : Int) * 4773412999020083205776605184 + (3943159421296895014004765625 : Int) * 3054984319372853251697027317760000) * (3054984319372853251697027317760000 : Int) = (591941213175950334887144180812427 : Int) * 3054984319372853251697027317760000 * 4773412999020083205776605184 := rfl
  have hBridge77 : ((q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.hi)) = N3.frac (591941213175950334887144180812427) (3054984319372853251697027317760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (763746079843213312924256829440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (213044054828 : Int) * 763746079843213312924256829440000 ≤ (147985303291799132082437722975951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503512145250232429066034375294976 rfl
  have hInt80 : (147985303291799132082437722975951 : Int) * 1099511627776 < ((213044054828 : Int)+1) * 763746079843213312924256829440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260233934592980883858222454145023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.lo))) = N3.frac (213044054828) 1099511627776 := root129_rdn_cert (213044054828 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3054984319372853251697027317760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((213044054832 : Int)-1) * 3054984319372853251697027317760000 < (591941213175950334887144180812427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474007720038087816511376800612351 rfl
  have hInt84 : (591941213175950334887144180812427 : Int) * 1099511627776 ≤ (213044054832 : Int) * 3054984319372853251697027317760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580976599334765435185650517147648 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.hi))) = N3.frac (213044054832) 1099511627776 := root129_rup_cert (213044054832 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P01.g.lo = N3.frac (53261013707) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (213044054828 : Int) * 274877906944 = (53261013707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.lo))) = q11EdgeS004G012082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P01.g.hi = N3.frac (13315253427) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (213044054832 : Int) * 68719476736 = (13315253427 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P01AtanValue.hi))) = q11EdgeS004G012082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P01.l.lo = N3.frac (176966897281) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176966897281 : Int) * 274877906944 = (176966897281 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.lo) = q11EdgeS004G012082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P01.l.hi = N3.frac (707867589125) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (707867589125 : Int) * 1099511627776 = (707867589125 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P01LogValue.hi) = q11EdgeS004G012082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P01.a.lo = N3.frac (330181266391) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (330181266391 : Int) * 274877906944 = (330181266391 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G012082P01AtanValue.lo = q11EdgeS004G012082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P01.a.hi = N3.frac (660362532783) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (660362532783 : Int) * 549755813888 = (660362532783 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G012082P01AtanValue.hi = q11EdgeS004G012082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P01_exact : edge (q11EdgeS004G012082X - pinnedEdge 1) q11EdgeS004G012082Y = q11EdgeS004G012082P01 := by
  rw [q11EdgeS004G012082P01U_exact]
  exact q11EdgeS004G012082P01AtU_exact

end Li2Lean.P0.Q11Data
end
