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
def q11EdgeS000G019082F03U : Rat := ((1845984197762664497301 : Rat) / 312569913953867245000)
def q11EdgeS000G019082F03LogArgument : Rat := ((3407772232066179034938003690037387036284601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082F03AtanArgument : Rat := ((1845984197762664497301 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082F03U_exact : q11EdgeS000G019082X + frequencyEdge 3 = q11EdgeS000G019082F03U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 2 + (7 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (1845984197762664497301 : Int) * 312569913953867245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G019082X + frequencyEdge 3) = N3.frac (1845984197762664497301) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082F03U = N3.frac (1845984197762664497301) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1845984197762664497301 : Int) * 312569913953867245000 = (1845984197762664497301 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X + frequencyEdge 3) = q11EdgeS000G019082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082F03LogArgument_exact : q11EdgeS000G019082F03U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082F03LogArgument := by
  have hBridge1 : q11EdgeS000G019082F03U = N3.frac (1845984197762664497301) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845984197762664497301 : Int) * (1845984197762664497301 : Int) * (97699951109127973476262091083890025000000 : Int) = (3407657658389468028842847440037387036284601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082F03U * q11EdgeS000G019082F03U) = N3.frac (3407657658389468028842847440037387036284601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03U ^ 2) = (q11EdgeS000G019082F03U * q11EdgeS000G019082F03U) := pow_two q11EdgeS000G019082F03U
  have hBridge8 : (q11EdgeS000G019082F03U ^ 2) = N3.frac (3407657658389468028842847440037387036284601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3407657658389468028842847440037387036284601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (3407772232066179034938003690037387036284601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082F03U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (3407772232066179034938003690037387036284601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082F03LogArgument = N3.frac (3407772232066179034938003690037387036284601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3407772232066179034938003690037387036284601 : Int) * 97699951109127973476262091083890025000000 = (3407772232066179034938003690037387036284601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082F03U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082F03AtanArgument_exact : q11EdgeS000G019082F03U / q11EdgeS000G019082Y = q11EdgeS000G019082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G019082F03U = N3.frac (1845984197762664497301) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1845984197762664497301 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (1845984197762664497301 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082F03U / q11EdgeS000G019082Y) = N3.frac (1845984197762664497301) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082F03AtanArgument = N3.frac (1845984197762664497301) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1845984197762664497301 : Int) * 10703909412500000000 = (1845984197762664497301 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082F03U / q11EdgeS000G019082Y) = q11EdgeS000G019082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082F03LogK : Int := 5
def q11EdgeS000G019082F03LogDown : Rat := ((74904184305 : Rat) / 68719476736)
def q11EdgeS000G019082F03LogUp : Rat := ((1198466948881 : Rat) / 1099511627776)
def q11EdgeS000G019082F03LogY : Rat := ((6184707569 : Rat) / 143623661041)
theorem q11EdgeS000G019082F03LogK_exact : logRed q11EdgeS000G019082F03LogArgument = q11EdgeS000G019082F03LogK := by
  have hBridge1 : q11EdgeS000G019082F03LogArgument = N3.frac (3407772232066179034938003690037387036284601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36686454146659119846021352499571850124599 : Int) * 3407772232066179034938003690037387036284601 + (1279622746118996940064579430978272178610635 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082F03LogArgument.num = (3407772232066179034938003690037387036284601 : Int) ∧ q11EdgeS000G019082F03LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (-36686454146659119846021352499571850124599) (1279622746118996940064579430978272178610635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3407772232066179034938003690037387036284601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3407772232066179034938003690037387036284601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3407772232066179034938003690037387036284601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126398435492095151240386914684480800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3407772232066179034938003690037387036284601 : Int) * 1 * (3126398435492095151240386914684480800000000 : Int) = (3407772232066179034938003690037387036284601 : Int) * 97699951109127973476262091083890025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082F03LogArgument / pow2z (5 : Int)) = N3.frac (3407772232066179034938003690037387036284601) (3126398435492095151240386914684480800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3126398435492095151240386914684480800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126398435492095151240386914684480799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3407772232066179034938003690037387036284601 : Int) * 3 ≤ (4 : Int) * 3126398435492095151240386914684480800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2282277045769843500147536588625762091146197 rfl
  have hBridge42 : (q11EdgeS000G019082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3126398435492095151240386914684480800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126398435492095151240386914684480799999999 rfl
  have hInt45 : (2 : Int) * 3126398435492095151240386914684480800000000 ≤ (3407772232066179034938003690037387036284601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3970519825214346802333237240743199508853803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G019082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3407772232066179034938003690037387036284601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G019082F03LogDown_exact : rdn (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK) = q11EdgeS000G019082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogArgument = N3.frac (3407772232066179034938003690037387036284601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126398435492095151240386914684480800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3407772232066179034938003690037387036284601 : Int) * 1 * (3126398435492095151240386914684480800000000 : Int) = (3407772232066179034938003690037387036284601 : Int) * 97699951109127973476262091083890025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK) = N3.frac (3407772232066179034938003690037387036284601) (3126398435492095151240386914684480800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126398435492095151240386914684480800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198466948880 : Int) * 3126398435492095151240386914684480800000000 ≤ (3407772232066179034938003690037387036284601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1520557195620559404315402300060516712677376 rfl
  have hInt18 : (3407772232066179034938003690037387036284601 : Int) * 1099511627776 < ((1198466948880 : Int)+1) * 3126398435492095151240386914684480800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1605841239871535746924984614623964087322623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK)) = N3.frac (1198466948880) 1099511627776 := root129_rdn_cert (1198466948880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F03LogDown = N3.frac (74904184305) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198466948880 : Int) * 68719476736 = (74904184305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK)) = q11EdgeS000G019082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F03LogUp_exact : rup (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK) = q11EdgeS000G019082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogArgument = N3.frac (3407772232066179034938003690037387036284601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126398435492095151240386914684480800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3407772232066179034938003690037387036284601 : Int) * 1 * (3126398435492095151240386914684480800000000 : Int) = (3407772232066179034938003690037387036284601 : Int) * 97699951109127973476262091083890025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK) = N3.frac (3407772232066179034938003690037387036284601) (3126398435492095151240386914684480800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126398435492095151240386914684480800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198466948881 : Int)-1) * 3126398435492095151240386914684480800000000 < (3407772232066179034938003690037387036284601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520557195620559404315402300060516712677375 rfl
  have hInt18 : (3407772232066179034938003690037387036284601 : Int) * 1099511627776 ≤ (1198466948881 : Int) * 3126398435492095151240386914684480800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1605841239871535746924984614623964087322624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK)) = N3.frac (1198466948881) 1099511627776 := root129_rup_cert (1198466948881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082F03LogUp = N3.frac (1198466948881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198466948881 : Int) * 1099511627776 = (1198466948881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082F03LogArgument / pow2z q11EdgeS000G019082F03LogK)) = q11EdgeS000G019082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082F03LogY_exact : logCoordinate q11EdgeS000G019082F03LogDown = q11EdgeS000G019082F03LogY := by
  have hBridge1 : q11EdgeS000G019082F03LogDown = N3.frac (74904184305) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((74904184305 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (6184707569 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082F03LogDown - (1 : Rat)) = N3.frac (6184707569) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((74904184305 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143623661041 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082F03LogDown + (1 : Rat)) = N3.frac (143623661041) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6184707569 : Int) * 68719476736 * (143623661041 : Int) = (6184707569 : Int) * 68719476736 * (143623661041 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082F03LogDown - (1 : Rat)) / (q11EdgeS000G019082F03LogDown + (1 : Rat))) = N3.frac (6184707569) (143623661041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082F03LogDown = ((q11EdgeS000G019082F03LogDown - (1 : Rat)) / (q11EdgeS000G019082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082F03LogDown = N3.frac (6184707569) (143623661041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt23 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6184707569 : Int) * 143623661041 = (6184707569 : Int) * 143623661041 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082F03LogDown = q11EdgeS000G019082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082F03LogH0 : Rat := ((1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684 : Rat) / 1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495)
def q11EdgeS000G019082F03LogH1 : Rat := ((29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949 : Rat) / 89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895)
def q11EdgeS000G019082F03LogH2 : Rat := ((870095320095293919694026773502517860932804604369967343994486600624544 : Rat) / 4344713630788989932547261183699737746469768362294459868764168153769295)
def q11EdgeS000G019082F03LogH3 : Rat := ((6026539217951785153447730087581825317884536217 : Rat) / 42124927486150393329680696748216870326227026339)
def q11EdgeS000G019082F03LogH4 : Rat := ((227249571588447086248340 : Rat) / 2042147845071186059164419)
def q11EdgeS000G019082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F03LogP1 : Rat := ((38250607714045889761 : Rat) / 20627756010820061203681)
def q11EdgeS000G019082F03LogP2 : Rat := ((1463108990493826928288202538578164637121 : Rat) / 425504318041923164946269664123402730567949761)
def q11EdgeS000G019082F03LogP3 : Rat := ((55964808038273070694452357827046836614237478606410134418081 : Rat) / 8777199254119171580903557946868157063575289620796888623765996270241)
def q11EdgeS000G019082F03LogP4 : Rat := ((2140687918063865336808973925371630529162419400078294864510516773813257611168641 : Rat) / 181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121)
def q11EdgeS000G019082F03LogP5 : Rat := ((81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801 : Rat) / 3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401)
def q11EdgeS000G019082F03LogP6 : Rat := ((3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561 : Rat) / 77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081)
theorem q11EdgeS000G019082F03LogH6_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 6 0 = q11EdgeS000G019082F03LogH6 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082F03LogH5_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 5 1 = q11EdgeS000G019082F03LogH5 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38250607714045889761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20627756010820061203681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH6)) = q11EdgeS000G019082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 5 0 q11EdgeS000G019082F03LogH6 q11EdgeS000G019082F03LogH5 q11EdgeS000G019082F03LogH6_exact hBridge32
theorem q11EdgeS000G019082F03LogH4_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 4 2 = q11EdgeS000G019082F03LogH4 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH4 = N3.frac (227249571588447086248340) (2042147845071186059164419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226905316119020673240491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38250607714045889761 : Int) * (1 : Int) * (226905316119020673240491 : Int) = (38250607714045889761 : Int) * 20627756010820061203681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH5) = N3.frac (38250607714045889761) (226905316119020673240491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226905316119020673240491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2042147845071186059164419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226905316119020673240491 + (38250607714045889761 : Int) * 9) * (2042147845071186059164419 : Int) = (227249571588447086248340 : Int) * 9 * 226905316119020673240491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH5)) = N3.frac (227249571588447086248340) (2042147845071186059164419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2042147845071186059164419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2042147845071186059164419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227249571588447086248340 : Int) * 2042147845071186059164419 = (227249571588447086248340 : Int) * 2042147845071186059164419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH5)) = q11EdgeS000G019082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 4 1 q11EdgeS000G019082F03LogH5 q11EdgeS000G019082F03LogH4 q11EdgeS000G019082F03LogH5_exact hBridge32
theorem q11EdgeS000G019082F03LogH3_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 3 3 = q11EdgeS000G019082F03LogH3 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH3 = N3.frac (6026539217951785153447730087581825317884536217) (42124927486150393329680696748216870326227026339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F03LogH4 = N3.frac (227249571588447086248340) (2042147845071186059164419) := rfl
  have hInt19 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2042147845071186059164419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42124927486150393329680696748216870326227026339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38250607714045889761 : Int) * (227249571588447086248340 : Int) * (42124927486150393329680696748216870326227026339 : Int) = (8692434216014677779059123550843842709246740 : Int) * 20627756010820061203681 * 2042147845071186059164419 := rfl
  have hBridge23 : ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH4) = N3.frac (8692434216014677779059123550843842709246740) (42124927486150393329680696748216870326227026339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42124927486150393329680696748216870326227026339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42124927486150393329680696748216870326227026339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42124927486150393329680696748216870326227026339 + (8692434216014677779059123550843842709246740 : Int) * 7) * (42124927486150393329680696748216870326227026339 : Int) = (6026539217951785153447730087581825317884536217 : Int) * 7 * 42124927486150393329680696748216870326227026339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH4)) = N3.frac (6026539217951785153447730087581825317884536217) (42124927486150393329680696748216870326227026339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42124927486150393329680696748216870326227026339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42124927486150393329680696748216870326227026339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6026539217951785153447730087581825317884536217 : Int) * 42124927486150393329680696748216870326227026339 = (6026539217951785153447730087581825317884536217 : Int) * 42124927486150393329680696748216870326227026339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH4)) = q11EdgeS000G019082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 3 2 q11EdgeS000G019082F03LogH4 q11EdgeS000G019082F03LogH3 q11EdgeS000G019082F03LogH4_exact hBridge32
theorem q11EdgeS000G019082F03LogH2_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 2 4 = q11EdgeS000G019082F03LogH2 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH2 = N3.frac (870095320095293919694026773502517860932804604369967343994486600624544) (4344713630788989932547261183699737746469768362294459868764168153769295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F03LogH3 = N3.frac (6026539217951785153447730087581825317884536217) (42124927486150393329680696748216870326227026339) := rfl
  have hInt19 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42124927486150393329680696748216870326227026339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (868942726157797986509452236739947549293953672458891973752833630753859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38250607714045889761 : Int) * (6026539217951785153447730087581825317884536217 : Int) * (868942726157797986509452236739947549293953672458891973752833630753859 : Int) = (230518787499186636914907352514062327770186382215074048330593974137 : Int) * 20627756010820061203681 * 42124927486150393329680696748216870326227026339 := rfl
  have hBridge23 : ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH3) = N3.frac (230518787499186636914907352514062327770186382215074048330593974137) (868942726157797986509452236739947549293953672458891973752833630753859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (868942726157797986509452236739947549293953672458891973752833630753859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4344713630788989932547261183699737746469768362294459868764168153769295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 868942726157797986509452236739947549293953672458891973752833630753859 + (230518787499186636914907352514062327770186382215074048330593974137 : Int) * 5) * (4344713630788989932547261183699737746469768362294459868764168153769295 : Int) = (870095320095293919694026773502517860932804604369967343994486600624544 : Int) * 5 * 868942726157797986509452236739947549293953672458891973752833630753859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH3)) = N3.frac (870095320095293919694026773502517860932804604369967343994486600624544) (4344713630788989932547261183699737746469768362294459868764168153769295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4344713630788989932547261183699737746469768362294459868764168153769295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4344713630788989932547261183699737746469768362294459868764168153769295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (870095320095293919694026773502517860932804604369967343994486600624544 : Int) * 4344713630788989932547261183699737746469768362294459868764168153769295 = (870095320095293919694026773502517860932804604369967343994486600624544 : Int) * 4344713630788989932547261183699737746469768362294459868764168153769295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH3)) = q11EdgeS000G019082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 2 3 q11EdgeS000G019082F03LogH3 q11EdgeS000G019082F03LogH2 q11EdgeS000G019082F03LogH3_exact hBridge32
theorem q11EdgeS000G019082F03LogH1_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 1 5 = q11EdgeS000G019082F03LogH1 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH1 = N3.frac (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949) (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F03LogH2 = N3.frac (870095320095293919694026773502517860932804604369967343994486600624544) (4344713630788989932547261183699737746469768362294459868764168153769295) := rfl
  have hInt19 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4344713630788989932547261183699737746469768362294459868764168153769295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38250607714045889761 : Int) * (870095320095293919694026773502517860932804604369967343994486600624544 : Int) * (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) = (33281674762792277286032028557457452571582746713105028638477838096312531719552778774893984 : Int) * 20627756010820061203681 * 4344713630788989932547261183699737746469768362294459868764168153769295 := rfl
  have hBridge23 : ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH2) = N3.frac (33281674762792277286032028557457452571582746713105028638477838096312531719552778774893984) (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 + (33281674762792277286032028557457452571582746713105028638477838096312531719552778774893984 : Int) * 3) * (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) = (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949 : Int) * 3 * 89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH2)) = N3.frac (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949) (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949 : Int) * 89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 = (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949 : Int) * 89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH2)) = q11EdgeS000G019082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 1 4 q11EdgeS000G019082F03LogH2 q11EdgeS000G019082F03LogH1 q11EdgeS000G019082F03LogH2_exact hBridge32
theorem q11EdgeS000G019082F03LogH0_exact : hsum (q11EdgeS000G019082F03LogY ^ 2) 0 6 = q11EdgeS000G019082F03LogH0 := by
  have hBridge1 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt2 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge6 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge8 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082F03LogH0 = N3.frac (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684) (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082F03LogH1 = N3.frac (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949) (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895) := rfl
  have hInt19 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38250607714045889761 : Int) * (29907179245695938681501141494193749899201688217340248561726587091930203238324781297067818949 : Int) * (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) = (1143967781160770206736867698842377678609386551838585959760946657439656485966448021974273391325874484798360881189 : Int) * 20627756010820061203681 * 89621692712799439212645328396908877339890316411881430599264327761501672119815685554878774895 := rfl
  have hBridge23 : ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH1) = N3.frac (1143967781160770206736867698842377678609386551838585959760946657439656485966448021974273391325874484798360881189) (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 + (1143967781160770206736867698842377678609386551838585959760946657439656485966448021974273391325874484798360881189 : Int) * 1) * (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) = (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684 : Int) * 1 * 1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH1)) = N3.frac (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684) (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684 : Int) * 1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 = (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684 : Int) * 1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082F03LogY ^ 2) * q11EdgeS000G019082F03LogH1)) = q11EdgeS000G019082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 0 5 q11EdgeS000G019082F03LogH1 q11EdgeS000G019082F03LogH0 q11EdgeS000G019082F03LogH1_exact hBridge32
theorem q11EdgeS000G019082F03LogP0_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F03LogP0 := by
  have hBridge1 : q11EdgeS000G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082F03LogP1_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F03LogP1 := by
  have hBridge1 : q11EdgeS000G019082F03LogP1 = N3.frac (38250607714045889761) (20627756010820061203681) := rfl
  have hBridge2 : q11EdgeS000G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt4 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge8 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge10 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38250607714045889761 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 1 * 20627756010820061203681 := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogP0 * (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38250607714045889761 : Int) * 20627756010820061203681 = (38250607714045889761 : Int) * 20627756010820061203681 := rfl
  have hBridge19 : (q11EdgeS000G019082F03LogP0 * (q11EdgeS000G019082F03LogY ^ 2)) = q11EdgeS000G019082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 0 q11EdgeS000G019082F03LogP0 q11EdgeS000G019082F03LogP1 q11EdgeS000G019082F03LogP0_exact hBridge19
theorem q11EdgeS000G019082F03LogP2_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F03LogP2 := by
  have hBridge1 : q11EdgeS000G019082F03LogP2 = N3.frac (1463108990493826928288202538578164637121) (425504318041923164946269664123402730567949761) := rfl
  have hBridge2 : q11EdgeS000G019082F03LogP1 = N3.frac (38250607714045889761) (20627756010820061203681) := rfl
  have hBridge3 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt4 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge8 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge10 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge9.trans hBridge8
  have hInt11 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (425504318041923164946269664123402730567949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38250607714045889761 : Int) * (38250607714045889761 : Int) * (425504318041923164946269664123402730567949761 : Int) = (1463108990493826928288202538578164637121 : Int) * 20627756010820061203681 * 20627756010820061203681 := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogP1 * (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (1463108990493826928288202538578164637121) (425504318041923164946269664123402730567949761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425504318041923164946269664123402730567949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (425504318041923164946269664123402730567949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1463108990493826928288202538578164637121 : Int) * 425504318041923164946269664123402730567949761 = (1463108990493826928288202538578164637121 : Int) * 425504318041923164946269664123402730567949761 := rfl
  have hBridge19 : (q11EdgeS000G019082F03LogP1 * (q11EdgeS000G019082F03LogY ^ 2)) = q11EdgeS000G019082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 1 q11EdgeS000G019082F03LogP1 q11EdgeS000G019082F03LogP2 q11EdgeS000G019082F03LogP1_exact hBridge19
theorem q11EdgeS000G019082F03LogP3_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F03LogP3 := by
  have hBridge1 : q11EdgeS000G019082F03LogP3 = N3.frac (55964808038273070694452357827046836614237478606410134418081) (8777199254119171580903557946868157063575289620796888623765996270241) := rfl
  have hBridge2 : q11EdgeS000G019082F03LogP2 = N3.frac (1463108990493826928288202538578164637121) (425504318041923164946269664123402730567949761) := rfl
  have hBridge3 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt4 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge8 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge10 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge9.trans hBridge8
  have hInt11 : (425504318041923164946269664123402730567949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8777199254119171580903557946868157063575289620796888623765996270241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1463108990493826928288202538578164637121 : Int) * (38250607714045889761 : Int) * (8777199254119171580903557946868157063575289620796888623765996270241 : Int) = (55964808038273070694452357827046836614237478606410134418081 : Int) * 425504318041923164946269664123402730567949761 * 20627756010820061203681 := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogP2 * (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (55964808038273070694452357827046836614237478606410134418081) (8777199254119171580903557946868157063575289620796888623765996270241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8777199254119171580903557946868157063575289620796888623765996270241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8777199254119171580903557946868157063575289620796888623765996270241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55964808038273070694452357827046836614237478606410134418081 : Int) * 8777199254119171580903557946868157063575289620796888623765996270241 = (55964808038273070694452357827046836614237478606410134418081 : Int) * 8777199254119171580903557946868157063575289620796888623765996270241 := rfl
  have hBridge19 : (q11EdgeS000G019082F03LogP2 * (q11EdgeS000G019082F03LogY ^ 2)) = q11EdgeS000G019082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 2 q11EdgeS000G019082F03LogP2 q11EdgeS000G019082F03LogP3 q11EdgeS000G019082F03LogP2_exact hBridge19
theorem q11EdgeS000G019082F03LogP4_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F03LogP4 := by
  have hBridge1 : q11EdgeS000G019082F03LogP4 = N3.frac (2140687918063865336808973925371630529162419400078294864510516773813257611168641) (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121) := rfl
  have hBridge2 : q11EdgeS000G019082F03LogP3 = N3.frac (55964808038273070694452357827046836614237478606410134418081) (8777199254119171580903557946868157063575289620796888623765996270241) := rfl
  have hBridge3 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt4 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge8 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge10 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge9.trans hBridge8
  have hInt11 : (8777199254119171580903557946868157063575289620796888623765996270241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55964808038273070694452357827046836614237478606410134418081 : Int) * (38250607714045889761 : Int) * (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 : Int) = (2140687918063865336808973925371630529162419400078294864510516773813257611168641 : Int) * 8777199254119171580903557946868157063575289620796888623765996270241 * 20627756010820061203681 := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogP3 * (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (2140687918063865336808973925371630529162419400078294864510516773813257611168641) (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2140687918063865336808973925371630529162419400078294864510516773813257611168641 : Int) * 181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 = (2140687918063865336808973925371630529162419400078294864510516773813257611168641 : Int) * 181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 := rfl
  have hBridge19 : (q11EdgeS000G019082F03LogP3 * (q11EdgeS000G019082F03LogY ^ 2)) = q11EdgeS000G019082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 3 q11EdgeS000G019082F03LogP3 q11EdgeS000G019082F03LogP4 q11EdgeS000G019082F03LogP3_exact hBridge19
theorem q11EdgeS000G019082F03LogP5_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F03LogP5 := by
  have hBridge1 : q11EdgeS000G019082F03LogP5 = N3.frac (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801) (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401) := rfl
  have hBridge2 : q11EdgeS000G019082F03LogP4 = N3.frac (2140687918063865336808973925371630529162419400078294864510516773813257611168641) (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121) := rfl
  have hBridge3 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt4 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge8 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge10 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge9.trans hBridge8
  have hInt11 : (181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2140687918063865336808973925371630529162419400078294864510516773813257611168641 : Int) * (38250607714045889761 : Int) * (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 : Int) = (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801 : Int) * 181053924672322099419485511912947226949273366488649354745988540932326610343061991019957121 * 20627756010820061203681 := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogP4 * (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801) (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801 : Int) * 3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 = (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801 : Int) * 3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 := rfl
  have hBridge19 : (q11EdgeS000G019082F03LogP4 * (q11EdgeS000G019082F03LogY ^ 2)) = q11EdgeS000G019082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 4 q11EdgeS000G019082F03LogP4 q11EdgeS000G019082F03LogP5 q11EdgeS000G019082F03LogP4_exact hBridge19
theorem q11EdgeS000G019082F03LogP6_exact : (q11EdgeS000G019082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F03LogP6 := by
  have hBridge1 : q11EdgeS000G019082F03LogP6 = N3.frac (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561) (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081) := rfl
  have hBridge2 : q11EdgeS000G019082F03LogP5 = N3.frac (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801) (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401) := rfl
  have hBridge3 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hInt4 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge8 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge10 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge9.trans hBridge8
  have hInt11 : (3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81882613792058523053738084537287299351628477424701644704863914075167699773973213439904633866184801 : Int) * (38250607714045889761 : Int) * (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 : Int) = (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561 : Int) * 3734736182942054766354063343825503997760779618539421522595183986884870572670221845106244613353073659540267362401 * 20627756010820061203681 := rfl
  have hBridge15 : (q11EdgeS000G019082F03LogP5 * (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561) (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561 : Int) * 77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 = (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561 : Int) * 77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 := rfl
  have hBridge19 : (q11EdgeS000G019082F03LogP5 * (q11EdgeS000G019082F03LogY ^ 2)) = q11EdgeS000G019082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03LogY ^ 2) 5 q11EdgeS000G019082F03LogP5 q11EdgeS000G019082F03LogP6 q11EdgeS000G019082F03LogP5_exact hBridge19
def q11EdgeS000G019082F03LogPositive : QI := ⟨((976342409375 : Rat) / 274877906944), ((3905369637501 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F03LogPositive_exact : logPos q11EdgeS000G019082F03LogArgument q11EdgeS000G019082F03LogK = q11EdgeS000G019082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082F03LogArgument q11EdgeS000G019082F03LogK q11EdgeS000G019082F03LogDown q11EdgeS000G019082F03LogUp q11EdgeS000G019082F03LogY q11EdgeS000G019082F03LogH0 q11EdgeS000G019082F03LogP6 q11EdgeS000G019082F03LogPositive
    q11EdgeS000G019082F03LogDown_exact q11EdgeS000G019082F03LogUp_exact q11EdgeS000G019082F03LogY_exact q11EdgeS000G019082F03LogH0_exact q11EdgeS000G019082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03LogDown = N3.frac (74904184305) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G019082F03LogUp = N3.frac (1198466948881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082F03LogY = N3.frac (6184707569) (143623661041) := rfl
  have hBridge7 : q11EdgeS000G019082F03LogH0 = N3.frac (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684) (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495) := rfl
  have hBridge8 : q11EdgeS000G019082F03LogP6 = N3.frac (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561) (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (74904184305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74904184304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (143623661041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143623661040 rfl
  have hInt15 : (0 : Int) * 143623661041 ≤ (6184707569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6184707569 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G019082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6184707569 : Int) * (1849838378337477879551998222892466856570195297728852239644377020165450589957726261349565357001097335957230705269684 : Int) * (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) = (11440709419930485078035313738197588840911324237671840956211180424906927896007064998598729018304873835000420603160622821038196 : Int) * 143623661041 * 1848694410556317109345261355193624478891585911177013653684616073508010933471759813327591083609771461472432344388495 := rfl
  have hBridge21 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0) = N3.frac (11440709419930485078035313738197588840911324237671840956211180424906927896007064998598729018304873835000420603160622821038196) (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11440709419930485078035313738197588840911324237671840956211180424906927896007064998598729018304873835000420603160622821038196 : Int) * (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) = (22881418839860970156070627476395177681822648475343681912422360849813855792014129997197458036609747670000841206321245642076392 : Int) * 1 * 265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) = N3.frac (22881418839860970156070627476395177681822648475343681912422360849813855792014129997197458036609747670000841206321245642076392) (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11064655789101513855375503340371022643694319000114489603562072715179617292597156826205978312685584291551086939572198034238787577552039587584662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6184707569 : Int) * (3132059738760754107435733682258494724069641346798949270886168339015655913372409836211332048371393204391066640499722561 : Int) * (11064655789101513855375503340371022643694319000114489603562072715179617292597156826205978312685584291551086939572198034238787577552039587584662321 : Int) = (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * 143623661041 * 77039226746510141938023620780088972886651810886242242197308567319488994452648773892815464320187119129510387952457723022309123102198081 := rfl
  have hBridge31 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) = N3.frac (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209) (11064655789101513855375503340371022643694319000114489603562072715179617292597156826205978312685584291551086939572198034238787577552039587584662321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (143623661041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6184707569 : Int) * (6184707569 : Int) * (20627756010820061203681 : Int) = (38250607714045889761 : Int) * 143623661041 * 143623661041 := rfl
  have hBridge36 : (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) = N3.frac (38250607714045889761) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G019082F03LogY ^ 2) = (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogY) := pow_two q11EdgeS000G019082F03LogY
  have hBridge38 : (q11EdgeS000G019082F03LogY ^ 2) = N3.frac (38250607714045889761) (20627756010820061203681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20627756010820061203681 - (38250607714045889761 : Int) * 1) * (20627756010820061203681 : Int) = (20589505403106015313920 : Int) * 1 * 20627756010820061203681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2)) = N3.frac (20589505403106015313920) (20627756010820061203681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11064655789101513855375503340371022643694319000114489603562072715179617292597156826205978312685584291551086939572198034238787577552039587584662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20627756010820061203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11044138297627508230918801928378760894754555364545336679941628696687472966318158710557360995757826715923381809398043557922341119795171053765918720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20589505403106015313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * 20627756010820061203681 * (11044138297627508230918801928378760894754555364545336679941628696687472966318158710557360995757826715923381809398043557922341119795171053765918720 : Int) = (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * 11064655789101513855375503340371022643694319000114489603562072715179617292597156826205978312685584291551086939572198034238787577552039587584662321 * (20589505403106015313920 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))) = N3.frac (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209) (11044138297627508230918801928378760894754555364545336679941628696687472966318158710557360995757826715923381809398043557922341119795171053765918720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11044138297627508230918801928378760894754555364545336679941628696687472966318158710557360995757826715923381809398043557922341119795171053765918720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * (5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 : Int) = (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * 1 * 11044138297627508230918801928378760894754555364545336679941628696687472966318158710557360995757826715923381809398043557922341119795171053765918720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2)))) = N3.frac (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209) (5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G019082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G019082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G019082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G019082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198466948881 : Int) * 68719476736 - (74904184305 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS000G019082F03LogUp - q11EdgeS000G019082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198466948880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (74904184305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1198466948880 : Int) = (1 : Int) * 1099511627776 * (74904184305 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G019082F03LogUp - q11EdgeS000G019082F03LogDown) / q11EdgeS000G019082F03LogDown) = N3.frac (1) (1198466948880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20247586878983765090017803535361061640383351501666450579892985943927033771583290969355161825556015645859533317229746522857625386291146931904184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22881418839860970156070627476395177681822648475343681912422360849813855792014129997197458036609747670000841206321245642076392 : Int) * 5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 - (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * 265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295) * (20247586878983765090017803535361061640383351501666450579892985943927033771583290969355161825556015645859533317229746522857625386291146931904184320 : Int) = (1744878136422404438597466531444554527729884351658300947476060718136684502886328928310722739847254937775975345112526204142616099854223821836682999 : Int) * 265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 * 5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) = N3.frac (1744878136422404438597466531444554527729884351658300947476060718136684502886328928310722739847254937775975345112526204142616099854223821836682999) (20247586878983765090017803535361061640383351501666450579892985943927033771583290969355161825556015645859533317229746522857625386291146931904184320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G019082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20247586878983765090017803535361061640383351501666450579892985943927033771583290969355161825556015645859533317229746522857625386291146931904184320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (386192071513819982338291235644551499183337240250901233289584845427075076514879054438689457427139580647650400490374498803284175611327112806400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1744878136422404438597466531444554527729884351658300947476060718136684502886328928310722739847254937775975345112526204142616099854223821836682999 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 20247586878983765090017803535361061640383351501666450579892985943927033771583290969355161825556015645859533317229746522857625386291146931904184320) * (386192071513819982338291235644551499183337240250901233289584845427075076514879054438689457427139580647650400490374498803284175611327112806400000000000000000000 : Int) = (1371720636901342413477700581976711551859887813920840363374089461662894780944370536183391165697095214643066313062940495824577582549377139010147515319930679136219 : Int) * 20247586878983765090017803535361061640383351501666450579892985943927033771583290969355161825556015645859533317229746522857625386291146931904184320 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogK : Rat) * L2.lo)) = N3.frac (1371720636901342413477700581976711551859887813920840363374089461662894780944370536183391165697095214643066313062940495824577582549377139010147515319930679136219) (386192071513819982338291235644551499183337240250901233289584845427075076514879054438689457427139580647650400490374498803284175611327112806400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12148552127390259054010682121216636984230010900999870347935791566356220262949974581613097095333609387515719990337847913714575231774688159142510592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22881418839860970156070627476395177681822648475343681912422360849813855792014129997197458036609747670000841206321245642076392 : Int) * 5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 + (19370873572873798608405621285732353334500077320662815476896716663718285136933951429786275603134829674272593887482036065416764209 : Int) * 265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295) * (12148552127390259054010682121216636984230010900999870347935791566356220262949974581613097095333609387515719990337847913714575231774688159142510592 : Int) = (1046926881853442748390323639511446593622664268217335240285976641798398800077350677346888246417739253725197860860766289284982764833492980935772319 : Int) * 265516259390131780753912750317885427080565394293818542347428259657734902107070032775127376085423707097991813796258184300123295 * 5522069148813754115459400964189380447377277682272668339970814348343736483159079355278680497878913357961690904699021778961170559897585526882959360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) = N3.frac (1046926881853442748390323639511446593622664268217335240285976641798398800077350677346888246417739253725197860860766289284982764833492980935772319) (12148552127390259054010682121216636984230010900999870347935791566356220262949974581613097095333609387515719990337847913714575231774688159142510592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12148552127390259054010682121216636984230010900999870347935791566356220262949974581613097095333609387515719990337847913714575231774688159142510592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198466948880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6749195626327921696672601178453687213461117167222150193297661981309011257194430323118387275185338548619844439076582174285875128763715643968061440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1046926881853442748390323639511446593622664268217335240285976641798398800077350677346888246417739253725197860860766289284982764833492980935772319 : Int) * 1198466948880 + (1 : Int) * 12148552127390259054010682121216636984230010900999870347935791566356220262949974581613097095333609387515719990337847913714575231774688159142510592) * (6749195626327921696672601178453687213461117167222150193297661981309011257194430323118387275185338548619844439076582174285875128763715643968061440 : Int) = (581626045479766384417522362214844638366431909568574003248660088181039310882163549429691629645167833316572576153704520751067711370416447190455043 : Int) * 12148552127390259054010682121216636984230010900999870347935791566356220262949974581613097095333609387515719990337847913714575231774688159142510592 * 1198466948880 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogUp - q11EdgeS000G019082F03LogDown) / q11EdgeS000G019082F03LogDown)) = N3.frac (581626045479766384417522362214844638366431909568574003248660088181039310882163549429691629645167833316572576153704520751067711370416447190455043) (6749195626327921696672601178453687213461117167222150193297661981309011257194430323118387275185338548619844439076582174285875128763715643968061440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G019082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6749195626327921696672601178453687213461117167222150193297661981309011257194430323118387275185338548619844439076582174285875128763715643968061440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (128730690504606660779430411881517166394445746750300411096528281809025025504959684812896485809046526882550133496791499601094725203775704268800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((581626045479766384417522362214844638366431909568574003248660088181039310882163549429691629645167833316572576153704520751067711370416447190455043 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6749195626327921696672601178453687213461117167222150193297661981309011257194430323118387275185338548619844439076582174285875128763715643968061440) * (128730690504606660779430411881517166394445746750300411096528281809025025504959684812896485809046526882550133496791499601094725203775704268800000000000000000000 : Int) = (457240212300554884862874391949561518497283850436001978643667207536992032202630619158107541822090343516660774909913775786256776560516092924017539393978356202167 : Int) * 6749195626327921696672601178453687213461117167222150193297661981309011257194430323118387275185338548619844439076582174285875128763715643968061440 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogUp - q11EdgeS000G019082F03LogDown) / q11EdgeS000G019082F03LogDown)) + ((q11EdgeS000G019082F03LogK : Rat) * L2.hi)) = N3.frac (457240212300554884862874391949561518497283850436001978643667207536992032202630619158107541822090343516660774909913775786256776560516092924017539393978356202167) (128730690504606660779430411881517166394445746750300411096528281809025025504959684812896485809046526882550133496791499601094725203775704268800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (386192071513819982338291235644551499183337240250901233289584845427075076514879054438689457427139580647650400490374498803284175611327112806400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905369637500 : Int) * 386192071513819982338291235644551499183337240250901233289584845427075076514879054438689457427139580647650400490374498803284175611327112806400000000000000000000 ≤ (1371720636901342413477700581976711551859887813920840363374089461662894780944370536183391165697095214643066313062940495824577582549377139010147515319930679136219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25229097666162648167478893376986565936822242839535303787264122161818553126914724051506471241492917920838274483724419769762573317148271298878432545314328018944 rfl
  have hInt114 : (1371720636901342413477700581976711551859887813920840363374089461662894780944370536183391165697095214643066313062940495824577582549377139010147515319930679136219 : Int) * 1099511627776 < ((3905369637500 : Int)+1) * 386192071513819982338291235644551499183337240250901233289584845427075076514879054438689457427139580647650400490374498803284175611327112806400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360962973847657334170812342267564933246514997411365929502320723265256523387964330387182986185646662726812126006650079033521602294178841507521567454685671981055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogK : Rat) * L2.lo))) = N3.frac (3905369637500) 1099511627776 := root129_rdn_cert (3905369637500 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (128730690504606660779430411881517166394445746750300411096528281809025025504959684812896485809046526882550133496791499601094725203775704268800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905369637501 : Int)-1) * 128730690504606660779430411881517166394445746750300411096528281809025025504959684812896485809046526882550133496791499601094725203775704268800000000000000000000 < (457240212300554884862874391949561518497283850436001978643667207536992032202630619158107541822090343516660774909913775786256776560516092924017539393978356202167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126512315357670136492226220495131827967943351905686596020616977123944009933749907368621682995876867267609164344781073732136089979541664647347000357383508590591 rfl
  have hInt118 : (457240212300554884862874391949561518497283850436001978643667207536992032202630619158107541822090343516660774909913775786256776560516092924017539393978356202167 : Int) * 1099511627776 ≤ (3905369637501 : Int) * 128730690504606660779430411881517166394445746750300411096528281809025025504959684812896485809046526882550133496791499601094725203775704268800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218375146936524287204191386385338426502394844613815075911304685081015571209777444274802813169659614940969152010425868958635224234039621452999642616491409408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogUp - q11EdgeS000G019082F03LogDown) / q11EdgeS000G019082F03LogDown)) + ((q11EdgeS000G019082F03LogK : Rat) * L2.hi))) = N3.frac (3905369637501) 1099511627776 := root129_rup_cert (3905369637501 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G019082F03LogPositive.lo = N3.frac (976342409375) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G019082F03LogPositive.hi = N3.frac (3905369637501) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905369637500 : Int) * 274877906944 = (976342409375 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogK : Rat) * L2.lo))) = q11EdgeS000G019082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905369637501 : Int) * 1099511627776 = (3905369637501 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082F03LogY * q11EdgeS000G019082F03LogP6) / ((1 : Rat) - (q11EdgeS000G019082F03LogY ^ 2))))) + ((q11EdgeS000G019082F03LogUp - q11EdgeS000G019082F03LogDown) / q11EdgeS000G019082F03LogDown)) + ((q11EdgeS000G019082F03LogK : Rat) * L2.hi))) = q11EdgeS000G019082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G019082F03LogValue : QI := ⟨((976342409375 : Rat) / 274877906944), ((3905369637501 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082F03LogValue_exact : logI q11EdgeS000G019082F03LogArgument = q11EdgeS000G019082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082F03LogArgument q11EdgeS000G019082F03LogK q11EdgeS000G019082F03LogPositive q11EdgeS000G019082F03LogValue q11EdgeS000G019082F03LogK_exact q11EdgeS000G019082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03LogArgument = N3.frac (3407772232066179034938003690037387036284601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (3407772232066179034938003690037387036284601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3407772232066179034938003690037387036284600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F03LogPositive.lo = N3.frac (976342409375) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G019082F03LogPositive.hi = N3.frac (3905369637501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082F03LogValue.lo = N3.frac (976342409375) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G019082F03LogValue.hi = N3.frac (3905369637501) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976342409375 : Int) * 274877906944 = (976342409375 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G019082F03LogPositive.lo = q11EdgeS000G019082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905369637501 : Int) * 1099511627776 = (3905369637501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082F03LogPositive.hi = q11EdgeS000G019082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082F03AtanMagnitude : Rat := ((1845984197762664497301 : Rat) / 10703909412500000000)
def q11EdgeS000G019082F03AtanReduced : Rat := ((10703909412500000000 : Rat) / 1845984197762664497301)
def q11EdgeS000G019082F03AtanRatio : Rat := ((10703909412500000000 : Rat) / 1845984197762664497301)
def q11EdgeS000G019082F03AtanDown : Rat := ((6375500329 : Rat) / 1099511627776)
def q11EdgeS000G019082F03AtanUp : Rat := ((3187750165 : Rat) / 549755813888)
def q11EdgeS000G019082F03AtanIndex : Nat := 0
theorem q11EdgeS000G019082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082F03AtanArgument = q11EdgeS000G019082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082F03AtanArgument = N3.frac (1845984197762664497301) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (1845984197762664497301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1845984197762664497301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082F03AtanMagnitude = N3.frac (1845984197762664497301) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1845984197762664497301 : Int) * 10703909412500000000 = (1845984197762664497301 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082F03AtanArgument = q11EdgeS000G019082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082F03AtanMagnitude = q11EdgeS000G019082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G019082F03AtanMagnitude = N3.frac (1845984197762664497301) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (1845984197762664497301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835280288350164497300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (1845984197762664497301 : Int) = (10703909412500000000 : Int) * 1 * (1845984197762664497301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082F03AtanMagnitude) = N3.frac (10703909412500000000) (1845984197762664497301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082F03AtanReduced = N3.frac (10703909412500000000) (1845984197762664497301) := rfl
  have hInt14 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 1845984197762664497301 = (10703909412500000000 : Int) * 1845984197762664497301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082F03AtanMagnitude) = q11EdgeS000G019082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082F03AtanIndex_exact : atIdx q11EdgeS000G019082F03AtanReduced = q11EdgeS000G019082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G019082F03AtanReduced = N3.frac (10703909412500000000) (1845984197762664497301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1845984197762664497301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845984197762664497300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 1845984197762664497301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1760352922462664497300 rfl
  have hBridge13 : q11EdgeS000G019082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082F03AtanIndex]
theorem q11EdgeS000G019082F03AtanRatio_exact : (q11EdgeS000G019082F03AtanReduced - (q11EdgeS000G019082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082F03AtanReduced * ((q11EdgeS000G019082F03AtanIndex : Rat) / 4)) = q11EdgeS000G019082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G019082F03AtanReduced = N3.frac (10703909412500000000) (1845984197762664497301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 1845984197762664497301) * (1845984197762664497301 : Int) = (10703909412500000000 : Int) * 1845984197762664497301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082F03AtanReduced - ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (1845984197762664497301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1845984197762664497301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082F03AtanReduced * ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082F03AtanReduced * ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (1845984197762664497301 : Int) = (10703909412500000000 : Int) * 1845984197762664497301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F03AtanReduced - ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F03AtanReduced * ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (1845984197762664497301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082F03AtanRatio = N3.frac (10703909412500000000) (1845984197762664497301) := rfl
  have hInt35 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1845984197762664497301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 1845984197762664497301 = (10703909412500000000 : Int) * 1845984197762664497301 := rfl
  have hBridge38 : ((q11EdgeS000G019082F03AtanReduced - ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082F03AtanReduced * ((q11EdgeS000G019082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082F03AtanDown_exact : rdn q11EdgeS000G019082F03AtanRatio = q11EdgeS000G019082F03AtanDown := by
  have hBridge1 : q11EdgeS000G019082F03AtanRatio = N3.frac (10703909412500000000) (1845984197762664497301) := rfl
  have hInt2 : 0 < (1845984197762664497301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6375500329 : Int) * 1845984197762664497301 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1540054275140854887971 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((6375500329 : Int)+1) * 1845984197762664497301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305929922621809609329 rfl
  have hBridge5 : (rdn q11EdgeS000G019082F03AtanRatio) = N3.frac (6375500329) 1099511627776 := root129_rdn_cert (6375500329 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6375500329 : Int) * 1099511627776 = (6375500329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082F03AtanRatio) = q11EdgeS000G019082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082F03AtanUp_exact : rup q11EdgeS000G019082F03AtanRatio = q11EdgeS000G019082F03AtanUp := by
  have hBridge1 : q11EdgeS000G019082F03AtanRatio = N3.frac (10703909412500000000) (1845984197762664497301) := rfl
  have hInt2 : 0 < (1845984197762664497301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6375500330 : Int)-1) * 1845984197762664497301 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540054275140854887970 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (6375500330 : Int) * 1845984197762664497301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305929922621809609330 rfl
  have hBridge5 : (rup q11EdgeS000G019082F03AtanRatio) = N3.frac (6375500330) 1099511627776 := root129_rup_cert (6375500330 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082F03AtanUp = N3.frac (3187750165) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6375500330 : Int) * 549755813888 = (3187750165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082F03AtanRatio) = q11EdgeS000G019082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082F03AtanH0 : Rat := ((813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G019082F03AtanH1 : Rat := ((224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G019082F03AtanH2 : Rat := ((111308691896084244630414507822279656963325698481716562608550089165083625663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G019082F03AtanH3 : Rat := ((13153170770948460294185955927615845435201469165245 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G019082F03AtanH4 : Rat := ((1208892562974628655435797 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G019082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082F03AtanP1 : Rat := ((40647004445079108241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082F03AtanP2 : Rat := ((1652178970358280784072132520603794114081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082F03AtanP3 : Rat := ((67156125952219263244900290498223520659739106500336101241521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082F03AtanP4 : Rat := ((2729695350094148853726541747424702723061668270803709021392227360438859642474561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082F03AtanP5 : Rat := ((110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082F03AtanP6 : Rat := ((4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082F03AtanH6_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 6 0 = q11EdgeS000G019082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082F03AtanH5_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 5 1 = q11EdgeS000G019082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40647004445079108241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH6)) = q11EdgeS000G019082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F03AtanDown ^ 2) 5 0 q11EdgeS000G019082F03AtanH6 q11EdgeS000G019082F03AtanH5 q11EdgeS000G019082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfbf8b51815721d1 : q11EdgeS000G019082F03AtanH4 = N3.frac (1208892562974628655435797) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanH4_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 4 2 = q11EdgeS000G019082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH4 = N3.frac (1208892562974628655435797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfbf8b51815721d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-40647004445079108241 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-3695182222279918931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH5) = N3.frac (-3695182222279918931) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-3695182222279918931 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208892562974628655435797 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH5)) = N3.frac (1208892562974628655435797) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208892562974628655435797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208892562974628655435797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH5)) = q11EdgeS000G019082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F03AtanDown ^ 2) 4 1 q11EdgeS000G019082F03AtanH5 q11EdgeS000G019082F03AtanH4 q11EdgeS000G019082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47f62236c44273ce : q11EdgeS000G019082F03AtanH3 = N3.frac (13153170770948460294185955927615845435201469165245) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanH3_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 3 3 = q11EdgeS000G019082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH3 = N3.frac (13153170770948460294185955927615845435201469165245) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47f62236c44273ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F03AtanH4 = N3.frac (1208892562974628655435797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfbf8b51815721d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-40647004445079108241 : Int) * (1208892562974628655435797 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-49137861380852806743938118671677385989103077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH4) = N3.frac (-49137861380852806743938118671677385989103077) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-49137861380852806743938118671677385989103077 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153170770948460294185955927615845435201469165245 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH4)) = N3.frac (13153170770948460294185955927615845435201469165245) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153170770948460294185955927615845435201469165245 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153170770948460294185955927615845435201469165245 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH4)) = q11EdgeS000G019082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F03AtanDown ^ 2) 3 2 q11EdgeS000G019082F03AtanH4 q11EdgeS000G019082F03AtanH3 q11EdgeS000G019082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05f1d74115068ce2 : q11EdgeS000G019082F03AtanH2 = N3.frac (111308691896084244630414507822279656963325698481716562608550089165083625663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanH2_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 2 4 = q11EdgeS000G019082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH2 = N3.frac (111308691896084244630414507822279656963325698481716562608550089165083625663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05f1d74115068ce2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F03AtanH3 = N3.frac (13153170770948460294185955927615845435201469165245) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47f62236c44273ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-40647004445079108241 : Int) * (13153170770948460294185955927615845435201469165245 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-534636990793626666646944904841906761157404289486350622220303270284045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH3) = N3.frac (-534636990793626666646944904841906761157404289486350622220303270284045) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-534636990793626666646944904841906761157404289486350622220303270284045 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111308691896084244630414507822279656963325698481716562608550089165083625663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH3)) = N3.frac (111308691896084244630414507822279656963325698481716562608550089165083625663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111308691896084244630414507822279656963325698481716562608550089165083625663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111308691896084244630414507822279656963325698481716562608550089165083625663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH3)) = q11EdgeS000G019082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F03AtanDown ^ 2) 2 3 q11EdgeS000G019082F03AtanH3 q11EdgeS000G019082F03AtanH2 q11EdgeS000G019082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b0937db245e4d9a : q11EdgeS000G019082F03AtanH1 = N3.frac (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanH1_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 1 5 = q11EdgeS000G019082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH1 = N3.frac (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b0937db245e4d9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F03AtanH2 = N3.frac (111308691896084244630414507822279656963325698481716562608550089165083625663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05f1d74115068ce2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-40647004445079108241 : Int) * (111308691896084244630414507822279656963325698481716562608550089165083625663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-4524364894276077204410836061025214273436076152441514969096841237226829240234919996279102388783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH2) = N3.frac (-4524364894276077204410836061025214273436076152441514969096841237226829240234919996279102388783) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-4524364894276077204410836061025214273436076152441514969096841237226829240234919996279102388783 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH2)) = N3.frac (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH2)) = q11EdgeS000G019082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F03AtanDown ^ 2) 1 4 q11EdgeS000G019082F03AtanH2 q11EdgeS000G019082F03AtanH1 q11EdgeS000G019082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4945e82ac048ae8 : q11EdgeS000G019082F03AtanH0 = N3.frac (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanH0_exact : hsum (-q11EdgeS000G019082F03AtanDown ^ 2) 0 6 = q11EdgeS000G019082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge8 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (-40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082F03AtanH0 = N3.frac (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4945e82ac048ae8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082F03AtanH1 = N3.frac (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b0937db245e4d9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-40647004445079108241 : Int) * (224274114406801282574272868311741946819010538771296099329470271980095844377727022832414740025951697 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-9116070925209432201720725128811269236511441524997484856938799200378430410625635525325910152272817211180218498100634977 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH1) = N3.frac (-9116070925209432201720725128811269236511441524997484856938799200378430410625635525325910152272817211180218498100634977) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-9116070925209432201720725128811269236511441524997484856938799200378430410625635525325910152272817211180218498100634977 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH1)) = N3.frac (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082F03AtanDown ^ 2)) * q11EdgeS000G019082F03AtanH1)) = q11EdgeS000G019082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082F03AtanDown ^ 2) 0 5 q11EdgeS000G019082F03AtanH1 q11EdgeS000G019082F03AtanH0 q11EdgeS000G019082F03AtanH1_exact hBridge33
theorem q11EdgeS000G019082F03AtanP0_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cf5f89847417617 : q11EdgeS000G019082F03AtanP1 = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanP1_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP1 = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cf5f89847417617
  have hBridge2 : q11EdgeS000G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge10 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40647004445079108241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03AtanP0 * (q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40647004445079108241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (40647004445079108241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F03AtanP0 * (q11EdgeS000G019082F03AtanDown ^ 2)) = q11EdgeS000G019082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03AtanDown ^ 2) 0 q11EdgeS000G019082F03AtanP0 q11EdgeS000G019082F03AtanP1 q11EdgeS000G019082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb5c48c1e1d90057 : q11EdgeS000G019082F03AtanP2 = N3.frac (1652178970358280784072132520603794114081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanP2_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP2 = N3.frac (1652178970358280784072132520603794114081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb5c48c1e1d90057
  have hBridge2 : q11EdgeS000G019082F03AtanP1 = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cf5f89847417617
  have hBridge3 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge10 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40647004445079108241 : Int) * (40647004445079108241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1652178970358280784072132520603794114081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03AtanP1 * (q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (1652178970358280784072132520603794114081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1652178970358280784072132520603794114081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1652178970358280784072132520603794114081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F03AtanP1 * (q11EdgeS000G019082F03AtanDown ^ 2)) = q11EdgeS000G019082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03AtanDown ^ 2) 1 q11EdgeS000G019082F03AtanP1 q11EdgeS000G019082F03AtanP2 q11EdgeS000G019082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6fc598871d00d416 : q11EdgeS000G019082F03AtanP3 = N3.frac (67156125952219263244900290498223520659739106500336101241521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanP3_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP3 = N3.frac (67156125952219263244900290498223520659739106500336101241521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fc598871d00d416
  have hBridge2 : q11EdgeS000G019082F03AtanP2 = N3.frac (1652178970358280784072132520603794114081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb5c48c1e1d90057
  have hBridge3 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge10 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1652178970358280784072132520603794114081 : Int) * (40647004445079108241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (67156125952219263244900290498223520659739106500336101241521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03AtanP2 * (q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (67156125952219263244900290498223520659739106500336101241521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67156125952219263244900290498223520659739106500336101241521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (67156125952219263244900290498223520659739106500336101241521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F03AtanP2 * (q11EdgeS000G019082F03AtanDown ^ 2)) = q11EdgeS000G019082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03AtanDown ^ 2) 2 q11EdgeS000G019082F03AtanP2 q11EdgeS000G019082F03AtanP3 q11EdgeS000G019082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd71a4ab38713973 : q11EdgeS000G019082F03AtanP4 = N3.frac (2729695350094148853726541747424702723061668270803709021392227360438859642474561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanP4_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP4 = N3.frac (2729695350094148853726541747424702723061668270803709021392227360438859642474561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd71a4ab38713973
  have hBridge2 : q11EdgeS000G019082F03AtanP3 = N3.frac (67156125952219263244900290498223520659739106500336101241521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fc598871d00d416
  have hBridge3 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge10 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67156125952219263244900290498223520659739106500336101241521 : Int) * (40647004445079108241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2729695350094148853726541747424702723061668270803709021392227360438859642474561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03AtanP3 * (q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (2729695350094148853726541747424702723061668270803709021392227360438859642474561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2729695350094148853726541747424702723061668270803709021392227360438859642474561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2729695350094148853726541747424702723061668270803709021392227360438859642474561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F03AtanP3 * (q11EdgeS000G019082F03AtanDown ^ 2)) = q11EdgeS000G019082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03AtanDown ^ 2) 3 q11EdgeS000G019082F03AtanP3 q11EdgeS000G019082F03AtanP4 q11EdgeS000G019082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b4341f69089629a : q11EdgeS000G019082F03AtanP5 = N3.frac (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanP5_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP5 = N3.frac (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b4341f69089629a
  have hBridge2 : q11EdgeS000G019082F03AtanP4 = N3.frac (2729695350094148853726541747424702723061668270803709021392227360438859642474561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd71a4ab38713973
  have hBridge3 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge10 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2729695350094148853726541747424702723061668270803709021392227360438859642474561 : Int) * (40647004445079108241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03AtanP4 * (q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F03AtanP4 * (q11EdgeS000G019082F03AtanDown ^ 2)) = q11EdgeS000G019082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03AtanDown ^ 2) 4 q11EdgeS000G019082F03AtanP4 q11EdgeS000G019082F03AtanP5 q11EdgeS000G019082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95e55c451307bd1a : q11EdgeS000G019082F03AtanP6 = N3.frac (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanP6_exact : (q11EdgeS000G019082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G019082F03AtanP6 = N3.frac (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95e55c451307bd1a
  have hBridge2 : q11EdgeS000G019082F03AtanP5 = N3.frac (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b4341f69089629a
  have hBridge3 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6375500329 : Int) * (6375500329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (40647004445079108241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082F03AtanDown ^ 2) = (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanDown) := pow_two q11EdgeS000G019082F03AtanDown
  have hBridge10 : (q11EdgeS000G019082F03AtanDown ^ 2) = N3.frac (40647004445079108241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110953939028988641023526224522260431899743068724843143026445258685167115515950982940785696407957201 : Int) * (40647004445079108241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082F03AtanP5 * (q11EdgeS000G019082F03AtanDown ^ 2)) = N3.frac (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082F03AtanP5 * (q11EdgeS000G019082F03AtanDown ^ 2)) = q11EdgeS000G019082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082F03AtanDown ^ 2) 5 q11EdgeS000G019082F03AtanP5 q11EdgeS000G019082F03AtanP6 q11EdgeS000G019082F03AtanP5_exact hBridge19
def q11EdgeS000G019082F03AtanSeries : QI := ⟨((81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Rat) / (4095 * 2 ^ 520)), ((81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G019082F03AtanShifted : QI := ⟨((81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Rat) / (4095 * 2 ^ 520)), ((81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G019082F03AtanPositive : QI := ⟨((419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937 : Rat) / (78105926513671875 * 2 ^ 520)), ((419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G019082F03AtanValue : QI := ⟨((430183349325 : Rat) / 274877906944), ((860366698651 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e2a7629d24adf98f : q11EdgeS000G019082F03AtanSeries.lo = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e341360735bd0d99 : q11EdgeS000G019082F03AtanSeries.hi = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanSeries_exact : atser q11EdgeS000G019082F03AtanRatio = q11EdgeS000G019082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082F03AtanRatio q11EdgeS000G019082F03AtanDown q11EdgeS000G019082F03AtanUp q11EdgeS000G019082F03AtanH0 q11EdgeS000G019082F03AtanP6 q11EdgeS000G019082F03AtanSeries
    q11EdgeS000G019082F03AtanDown_exact q11EdgeS000G019082F03AtanUp_exact q11EdgeS000G019082F03AtanH0_exact q11EdgeS000G019082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03AtanDown = N3.frac (6375500329) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082F03AtanUp = N3.frac (3187750165) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082F03AtanH0 = N3.frac (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4945e82ac048ae8
  have hBridge7 : q11EdgeS000G019082F03AtanP6 = N3.frac (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95e55c451307bd1a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6375500329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6375500329 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (6375500329 : Int) * (813399595526450996309412818455819929144620813299680409056800758511103622504894350672812960373091144085098318952917359778463 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (5185829388887355255173039209861897230226286683772360023536487815574990695433045736824760400214106551861530736481671562777402223614327 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanH0) = N3.frac (5185829388887355255173039209861897230226286683772360023536487815574990695433045736824760400214106551861530736481671562777402223614327) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6375500329 : Int) * (4509945252910337646486384337130739376115803396928128679042455636370896100842061615295746063389323446017551957574393441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) = N3.frac (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) / (13 : Rat)) = N3.frac (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((5185829388887355255173039209861897230226286683772360023536487815574990695433045736824760400214106551861530736481671562777402223614327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanH0) - ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) / (13 : Rat))) = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((5185829388887355255173039209861897230226286683772360023536487815574990695433045736824760400214106551861530736481671562777402223614327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28753157443701845872675029035397475808439559299214601982589511314650552456943381005356300459439086485172316245290139425070942089 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (81500679576449607344817551907335792329006355763254432937191686310870445050446374442196391443384163884382316814722438482466391160962089966243477505003943544211 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanH0) + ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) / (13 : Rat))) = N3.frac (81500679576449607344817551907335792329006355763254432937191686310870445050446374442196391443384163884382316814722438482466391160962089966243477505003943544211) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3187750165 : Int) * 1099511627776 - (6375500329 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082F03AtanUp - q11EdgeS000G019082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((81500679576449607344817551907335792329006355763254432937191686310870445050446374442196391443384163884382316814722438482466391160962089966243477505003943544211 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanH0) + ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F03AtanUp - q11EdgeS000G019082F03AtanDown)) = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082F03AtanSeries.lo = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a7629d24adf98f
  have hBridge52 : q11EdgeS000G019082F03AtanSeries.hi = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e341360735bd0d99
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanH0) - ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) / (13 : Rat))) = q11EdgeS000G019082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanH0) + ((q11EdgeS000G019082F03AtanDown * q11EdgeS000G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G019082F03AtanUp - q11EdgeS000G019082F03AtanDown)) = q11EdgeS000G019082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_592b195675490341 : q11EdgeS000G019082F03AtanShifted.lo = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81d90e91cbf26a82 : q11EdgeS000G019082F03AtanShifted.hi = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanShifted_exact : atanS q11EdgeS000G019082F03AtanReduced = q11EdgeS000G019082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082F03AtanReduced q11EdgeS000G019082F03AtanRatio q11EdgeS000G019082F03AtanIndex q11EdgeS000G019082F03AtanSeries q11EdgeS000G019082F03AtanShifted
    q11EdgeS000G019082F03AtanIndex_exact q11EdgeS000G019082F03AtanRatio_exact q11EdgeS000G019082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03AtanSeries.lo = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a7629d24adf98f
  have hBridge5 : q11EdgeS000G019082F03AtanSeries.hi = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e341360735bd0d99
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082F03AtanSeries.lo) = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082F03AtanSeries.hi) = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082F03AtanShifted.lo = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592b195675490341
  have hBridge17 : q11EdgeS000G019082F03AtanShifted.hi = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81d90e91cbf26a82
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082F03AtanSeries.lo) = q11EdgeS000G019082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082F03AtanSeries.hi) = q11EdgeS000G019082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a8f5519041ee2ed9 : q11EdgeS000G019082F03AtanPositive.lo = N3.frac (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d958cc8156e6344 : q11EdgeS000G019082F03AtanPositive.hi = N3.frac (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082F03AtanPositive_exact : atanP q11EdgeS000G019082F03AtanMagnitude = q11EdgeS000G019082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082F03AtanMagnitude q11EdgeS000G019082F03AtanReduced q11EdgeS000G019082F03AtanShifted q11EdgeS000G019082F03AtanPositive
    q11EdgeS000G019082F03AtanReduced_exact q11EdgeS000G019082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03AtanMagnitude = N3.frac (1845984197762664497301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (1845984197762664497301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835280288350164497300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082F03AtanShifted.lo = N3.frac (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592b195675490341
  have hBridge24 : q11EdgeS000G019082F03AtanShifted.hi = N3.frac (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81d90e91cbf26a82
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (81500679589233167658361540094843432985009371785294942331404743173638692800112271712663331657776817376427316436621929765408551281718949426650163033333201814931 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F03AtanShifted.hi) = N3.frac (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (81500679576449607344817551889221303139474192863469164644891276551553522691941175193164999315154315836507986781347969193019766675303530731710689667209250028141 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F03AtanShifted.lo) = N3.frac (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082F03AtanPositive.lo = N3.frac (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8f5519041ee2ed9
  have hBridge46 : q11EdgeS000G019082F03AtanPositive.hi = N3.frac (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d958cc8156e6344
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082F03AtanShifted.hi) = q11EdgeS000G019082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082F03AtanShifted.lo) = q11EdgeS000G019082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082F03AtanValue_exact : atanI q11EdgeS000G019082F03AtanArgument = q11EdgeS000G019082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082F03AtanArgument q11EdgeS000G019082F03AtanMagnitude q11EdgeS000G019082F03AtanPositive q11EdgeS000G019082F03AtanValue
    q11EdgeS000G019082F03AtanMagnitude_exact q11EdgeS000G019082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03AtanArgument = N3.frac (1845984197762664497301) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (1845984197762664497301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1845984197762664497301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082F03AtanPositive.lo = N3.frac (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8f5519041ee2ed9
  have hBridge10 : q11EdgeS000G019082F03AtanPositive.hi = N3.frac (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d958cc8156e6344
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1720733397300 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164675006805368483737841769642496968587405703340069078530382203697314555668746272256519576142980112893981366186275083312493744596815290405758895980300791243646613522703450112 rfl
  have hInt13 : (419561370237767263662496703023533565800228580706122301028844556348663046455144955395816316177919605954923171848249273882473184471477390589354845662023052244598644311957874937 : Int) * 1099511627776 < ((1720733397300 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103415683981325535416238466527683401979137280230857927728299359349758802256796573788420244418511437576676253243772086503161148714292723285308710429269103156353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G019082F03AtanPositive.lo) = N3.frac (1720733397300) 1099511627776 := root129_rdn_cert (1720733397300 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1720733397302 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164675008279212643210081276979286928601438110003125743761800116280961037411431084329513825392455311443129361181604847969513377997367369161606999524552307216898041201645584383 rfl
  have hInt17 : (419561370238011090726702299074772755840867740640212372530544181564332721504675879547864624181968067971477509044152014391105250351190176386075245703951745079983418073986193159 : Int) * 1099511627776 ≤ (1720733397302 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103415682507481375943998959190893441965104873567801262496881446766112320514111761715425995169036239027528258248442321846141515313740644529460606885017587183101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G019082F03AtanPositive.hi) = N3.frac (1720733397302) 1099511627776 := root129_rup_cert (1720733397302 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082F03AtanValue.lo = N3.frac (430183349325) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G019082F03AtanValue.hi = N3.frac (860366698651) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720733397300 : Int) * 274877906944 = (430183349325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082F03AtanPositive.lo) = q11EdgeS000G019082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720733397302 : Int) * 549755813888 = (860366698651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082F03AtanPositive.hi) = q11EdgeS000G019082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082F03 : EV := ⟨⟨((2548810252953 : Rat) / 549755813888), ((2548810252955 : Rat) / 549755813888)⟩, ⟨((976342409375 : Rat) / 549755813888), ((3905369637501 : Rat) / 2199023255552)⟩, ⟨((430183349325 : Rat) / 274877906944), ((860366698651 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G019082F03AtU_exact : edge q11EdgeS000G019082F03U q11EdgeS000G019082Y = q11EdgeS000G019082F03 := by
  refine q11Edge082_exact q11EdgeS000G019082F03U q11EdgeS000G019082Y q11EdgeS000G019082F03LogArgument q11EdgeS000G019082F03AtanArgument q11EdgeS000G019082F03LogValue q11EdgeS000G019082F03AtanValue q11EdgeS000G019082F03
    q11EdgeS000G019082F03LogArgument_exact q11EdgeS000G019082F03AtanArgument_exact q11EdgeS000G019082F03LogValue_exact q11EdgeS000G019082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082F03U = N3.frac (1845984197762664497301) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (1845984197762664497301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1845984197762664497301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082F03LogValue.lo = N3.frac (976342409375) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G019082F03LogValue.hi = N3.frac (3905369637501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976342409375 : Int) * (549755813888 : Int) = (976342409375 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) = N3.frac (976342409375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905369637501 : Int) * (2199023255552 : Int) = (3905369637501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) = N3.frac (3905369637501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082F03AtanValue.lo = N3.frac (430183349325) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G019082F03AtanValue.hi = N3.frac (860366698651) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976342409375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426586595487 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) - (1 : Rat)) = N3.frac (426586595487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13218240572508493489236869120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1845984197762664497301 : Int) * (426586595487 : Int) * (13218240572508493489236869120000 : Int) = (60574778018951997718572145406199 : Int) * 312569913953867245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) - (1 : Rat))) = N3.frac (60574778018951997718572145406199) (13218240572508493489236869120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (430183349325 : Int) * (536991023258157548000247808 : Int) = (28779022512129018884765625 : Int) * 62513982790773449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.lo) = N3.frac (28779022512129018884765625) (536991023258157548000247808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13218240572508493489236869120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((60574778018951997718572145406199 : Int) * 536991023258157548000247808 + (28779022512129018884765625 : Int) * 13218240572508493489236869120000) * (171837127442610415360079298560000 : Int) = (796681401450257256384562890280587 : Int) * 13218240572508493489236869120000 * 536991023258157548000247808 := rfl
  have hBridge57 : ((q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.lo)) = N3.frac (796681401450257256384562890280587) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905369637501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706346381949 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706346381949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1845984197762664497301 : Int) * (1706346381949 : Int) * (687348509770441661440317194240000 : Int) = (3149888456987349865563514225619649 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) - (1 : Rat))) = N3.frac (3149888456987349865563514225619649) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (860366698651 : Int) * (1073982046516315096000495616 : Int) = (57558045024324937203359375 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.hi) = N3.frac (57558045024324937203359375) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3149888456987349865563514225619649 : Int) * 1073982046516315096000495616 + (57558045024324937203359375 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (3186725605802917825373664225619649 : Int) * 687348509770441661440317194240000 * 1073982046516315096000495616 := rfl
  have hBridge77 : ((q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.hi)) = N3.frac (3186725605802917825373664225619649) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171837127442610415360079298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5097620505906 : Int) * 171837127442610415360079298560000 ≤ (796681401450257256384562890280587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3781532234285048946684447424512 rfl
  have hInt80 : (796681401450257256384562890280587 : Int) * 1099511627776 < ((5097620505906 : Int)+1) * 171837127442610415360079298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168055595208325366413394851135487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.lo))) = N3.frac (5097620505906) 1099511627776 := root129_rdn_cert (5097620505906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5097620505910 : Int)-1) * 687348509770441661440317194240000 < (3186725605802917825373664225619649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29837981203434841578573475610623 rfl
  have hInt84 : (3186725605802917825373664225619649 : Int) * 1099511627776 ≤ (5097620505910 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657510528567006819861743718629376 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.hi))) = N3.frac (5097620505910) 1099511627776 := root129_rup_cert (5097620505910 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082F03.g.lo = N3.frac (2548810252953) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5097620505906 : Int) * 549755813888 = (2548810252953 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.lo))) = q11EdgeS000G019082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082F03.g.hi = N3.frac (2548810252955) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5097620505910 : Int) * 549755813888 = (2548810252955 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082F03AtanValue.hi))) = q11EdgeS000G019082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082F03.l.lo = N3.frac (976342409375) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976342409375 : Int) * 549755813888 = (976342409375 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.lo) = q11EdgeS000G019082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082F03.l.hi = N3.frac (3905369637501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905369637501 : Int) * 2199023255552 = (3905369637501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082F03LogValue.hi) = q11EdgeS000G019082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082F03.a.lo = N3.frac (430183349325) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430183349325 : Int) * 274877906944 = (430183349325 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G019082F03AtanValue.lo = q11EdgeS000G019082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082F03.a.hi = N3.frac (860366698651) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860366698651 : Int) * 549755813888 = (860366698651 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G019082F03AtanValue.hi = q11EdgeS000G019082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082F03_exact : edge (q11EdgeS000G019082X + frequencyEdge 3) q11EdgeS000G019082Y = q11EdgeS000G019082F03 := by
  rw [q11EdgeS000G019082F03U_exact]
  exact q11EdgeS000G019082F03AtU_exact

end Li2Lean.P0.Q11Data
end
