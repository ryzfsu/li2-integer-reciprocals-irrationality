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
def q11EdgeS000G019082P06U : Rat := ((439419584970261894801 : Rat) / 312569913953867245000)
def q11EdgeS000G019082P06LogArgument : Rat := ((193204145332148219405578760070826790829601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082P06AtanArgument : Rat := ((439419584970261894801 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082P06U_exact : q11EdgeS000G019082X - pinnedEdge 6 = q11EdgeS000G019082P06U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (32 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (439419584970261894801 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 6) = N3.frac (439419584970261894801) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P06U = N3.frac (439419584970261894801) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (439419584970261894801 : Int) * 312569913953867245000 = (439419584970261894801 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 6) = q11EdgeS000G019082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P06LogArgument_exact : q11EdgeS000G019082P06U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P06LogArgument := by
  have hBridge1 : q11EdgeS000G019082P06U = N3.frac (439419584970261894801) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (439419584970261894801 : Int) * (439419584970261894801 : Int) * (97699951109127973476262091083890025000000 : Int) = (193089571655437213310422510070826790829601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082P06U * q11EdgeS000G019082P06U) = N3.frac (193089571655437213310422510070826790829601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06U ^ 2) = (q11EdgeS000G019082P06U * q11EdgeS000G019082P06U) := pow_two q11EdgeS000G019082P06U
  have hBridge8 : (q11EdgeS000G019082P06U ^ 2) = N3.frac (193089571655437213310422510070826790829601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((193089571655437213310422510070826790829601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (193204145332148219405578760070826790829601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P06U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (193204145332148219405578760070826790829601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P06LogArgument = N3.frac (193204145332148219405578760070826790829601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193204145332148219405578760070826790829601 : Int) * 97699951109127973476262091083890025000000 = (193204145332148219405578760070826790829601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P06U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P06AtanArgument_exact : q11EdgeS000G019082P06U / q11EdgeS000G019082Y = q11EdgeS000G019082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P06U = N3.frac (439419584970261894801) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (439419584970261894801 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (439419584970261894801 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P06U / q11EdgeS000G019082Y) = N3.frac (439419584970261894801) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P06AtanArgument = N3.frac (439419584970261894801) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (439419584970261894801 : Int) * 10703909412500000000 = (439419584970261894801 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P06U / q11EdgeS000G019082Y) = q11EdgeS000G019082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P06LogK : Int := 1
def q11EdgeS000G019082P06LogDown : Rat := ((1087156144479 : Rat) / 1099511627776)
def q11EdgeS000G019082P06LogUp : Rat := ((33973629515 : Rat) / 34359738368)
def q11EdgeS000G019082P06LogY : Rat := ((-12355483297 : Rat) / 2186667772255)
theorem q11EdgeS000G019082P06LogK_exact : logRed q11EdgeS000G019082P06LogArgument = q11EdgeS000G019082P06LogK := by
  have hBridge1 : q11EdgeS000G019082P06LogArgument = N3.frac (193204145332148219405578760070826790829601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36634462817627102359203696834481240669599 : Int) * 193204145332148219405578760070826790829601 + (72445584650049281946203625668115592419118 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P06LogArgument.num = (193204145332148219405578760070826790829601 : Int) ∧ q11EdgeS000G019082P06LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (-36634462817627102359203696834481240669599) (72445584650049281946203625668115592419118) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193204145332148219405578760070826790829601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193204145332148219405578760070826790829601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193204145332148219405578760070826790829601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195399902218255946952524182167780050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193204145332148219405578760070826790829601 : Int) * 1 * (195399902218255946952524182167780050000000 : Int) = (193204145332148219405578760070826790829601 : Int) * 97699951109127973476262091083890025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P06LogArgument / pow2z (1 : Int)) = N3.frac (193204145332148219405578760070826790829601) (195399902218255946952524182167780050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195399902218255946952524182167780050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195399902218255946952524182167780049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193204145332148219405578760070826790829601 : Int) * 3 ≤ (4 : Int) * 195399902218255946952524182167780050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201987172876579129593360448458639827511197 rfl
  have hBridge42 : (q11EdgeS000G019082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195399902218255946952524182167780050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195399902218255946952524182167780049999999 rfl
  have hInt45 : (2 : Int) * 195399902218255946952524182167780050000000 ≤ (193204145332148219405578760070826790829601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188812631559932764311687915876920272488803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193204145332148219405578760070826790829601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G019082P06LogDown_exact : rdn (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK) = q11EdgeS000G019082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogArgument = N3.frac (193204145332148219405578760070826790829601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195399902218255946952524182167780050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193204145332148219405578760070826790829601 : Int) * 1 * (195399902218255946952524182167780050000000 : Int) = (193204145332148219405578760070826790829601 : Int) * 97699951109127973476262091083890025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK) = N3.frac (193204145332148219405578760070826790829601) (195399902218255946952524182167780050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195399902218255946952524182167780050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087156144479 : Int) * 195399902218255946952524182167780050000000 ≤ (193204145332148219405578760070826790829601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48426045008554078310114378711021004597376 rfl
  have hInt18 : (193204145332148219405578760070826790829601 : Int) * 1099511627776 < ((1087156144479 : Int)+1) * 195399902218255946952524182167780050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146973857209701868642409803456759045402623 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK)) = N3.frac (1087156144479) 1099511627776 := root129_rdn_cert (1087156144479 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P06LogDown = N3.frac (1087156144479) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087156144479 : Int) * 1099511627776 = (1087156144479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK)) = q11EdgeS000G019082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P06LogUp_exact : rup (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK) = q11EdgeS000G019082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogArgument = N3.frac (193204145332148219405578760070826790829601) (97699951109127973476262091083890025000000) := rfl
  have hInt10 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195399902218255946952524182167780050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193204145332148219405578760070826790829601 : Int) * 1 * (195399902218255946952524182167780050000000 : Int) = (193204145332148219405578760070826790829601 : Int) * 97699951109127973476262091083890025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK) = N3.frac (193204145332148219405578760070826790829601) (195399902218255946952524182167780050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195399902218255946952524182167780050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087156144480 : Int)-1) * 195399902218255946952524182167780050000000 < (193204145332148219405578760070826790829601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48426045008554078310114378711021004597375 rfl
  have hInt18 : (193204145332148219405578760070826790829601 : Int) * 1099511627776 ≤ (1087156144480 : Int) * 195399902218255946952524182167780050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146973857209701868642409803456759045402624 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK)) = N3.frac (1087156144480) 1099511627776 := root129_rup_cert (1087156144480 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P06LogUp = N3.frac (33973629515) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087156144480 : Int) * 34359738368 = (33973629515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P06LogArgument / pow2z q11EdgeS000G019082P06LogK)) = q11EdgeS000G019082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P06LogY_exact : logCoordinate q11EdgeS000G019082P06LogDown = q11EdgeS000G019082P06LogY := by
  have hBridge1 : q11EdgeS000G019082P06LogDown = N3.frac (1087156144479) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087156144479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12355483297 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P06LogDown - (1 : Rat)) = N3.frac (-12355483297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087156144479 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186667772255 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P06LogDown + (1 : Rat)) = N3.frac (2186667772255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12355483297 : Int) * 1099511627776 * (2186667772255 : Int) = (-12355483297 : Int) * 1099511627776 * (2186667772255 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P06LogDown - (1 : Rat)) / (q11EdgeS000G019082P06LogDown + (1 : Rat))) = N3.frac (-12355483297) (2186667772255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P06LogDown = ((q11EdgeS000G019082P06LogDown - (1 : Rat)) / (q11EdgeS000G019082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P06LogDown = N3.frac (-12355483297) (2186667772255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt23 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12355483297 : Int) * 2186667772255 = (-12355483297 : Int) * 2186667772255 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P06LogDown = q11EdgeS000G019082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P06LogH0 : Rat := ((1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012 : Rat) / 1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125)
def q11EdgeS000G019082P06LogH1 : Rat := ((120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143 : Rat) / 362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125)
def q11EdgeS000G019082P06LogH2 : Rat := ((15151999935852371434355253725711416039045895704506813781455917076159101661152 : Rat) / 75758271985853744317972539122608346314232782338116741362169435078947520203125)
def q11EdgeS000G019082P06LogH3 : Rat := ((2263482786229512088928760060626441361027778399381103 : Rat) / 15843986057552623531772846808992338729879094675683125)
def q11EdgeS000G019082P06LogH4 : Rat := ((52598049330112612039547156 : Rat) / 473370078675645810230717475)
def q11EdgeS000G019082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P06LogP1 : Rat := ((152657967502445990209 : Rat) / 4781515946218644547785025)
def q11EdgeS000G019082P06LogP2 : Rat := ((23304455041977856037667663283102523863681 : Rat) / 22862894743943179699527917473293418080633614250625)
def q11EdgeS000G019082P06LogP3 : Rat := ((3557610740460469151576707437135755026736166096881252576699329 : Rat) / 109319295794882747933582307536231379962817867731770189555800050618971890625)
def q11EdgeS000G019082P06LogP4 : Rat := ((543097624803567115814749125391581547263142814891519302712226712992070080270869761 : Rat) / 522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625)
def q11EdgeS000G019082P06LogP5 : Rat := ((82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049 : Rat) / 2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625)
def q11EdgeS000G019082P06LogP6 : Rat := ((12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241 : Rat) / 11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625)
theorem q11EdgeS000G019082P06LogH6_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 6 0 = q11EdgeS000G019082P06LogH6 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P06LogH5_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 5 1 = q11EdgeS000G019082P06LogH5 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152657967502445990209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4781515946218644547785025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH6)) = q11EdgeS000G019082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 5 0 q11EdgeS000G019082P06LogH6 q11EdgeS000G019082P06LogH5 q11EdgeS000G019082P06LogH6_exact hBridge32
theorem q11EdgeS000G019082P06LogH4_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 4 2 = q11EdgeS000G019082P06LogH4 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH4 = N3.frac (52598049330112612039547156) (473370078675645810230717475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52596675408405090025635275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152657967502445990209 : Int) * (1 : Int) * (52596675408405090025635275 : Int) = (152657967502445990209 : Int) * 4781515946218644547785025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH5) = N3.frac (152657967502445990209) (52596675408405090025635275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52596675408405090025635275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473370078675645810230717475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52596675408405090025635275 + (152657967502445990209 : Int) * 9) * (473370078675645810230717475 : Int) = (52598049330112612039547156 : Int) * 9 * 52596675408405090025635275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH5)) = N3.frac (52598049330112612039547156) (473370078675645810230717475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473370078675645810230717475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473370078675645810230717475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52598049330112612039547156 : Int) * 473370078675645810230717475 = (52598049330112612039547156 : Int) * 473370078675645810230717475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH5)) = q11EdgeS000G019082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 4 1 q11EdgeS000G019082P06LogH5 q11EdgeS000G019082P06LogH4 q11EdgeS000G019082P06LogH5_exact hBridge32
theorem q11EdgeS000G019082P06LogH3_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 3 3 = q11EdgeS000G019082P06LogH3 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH3 = N3.frac (2263482786229512088928760060626441361027778399381103) (15843986057552623531772846808992338729879094675683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P06LogH4 = N3.frac (52598049330112612039547156) (473370078675645810230717475) := rfl
  have hInt19 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473370078675645810230717475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2263426579650374790253263829856048389982727810811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152657967502445990209 : Int) * (52598049330112612039547156 : Int) * (2263426579650374790253263829856048389982727810811875 : Int) = (8029511305328382213747252913281577864369795604 : Int) * 4781515946218644547785025 * 473370078675645810230717475 := rfl
  have hBridge23 : ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH4) = N3.frac (8029511305328382213747252913281577864369795604) (2263426579650374790253263829856048389982727810811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2263426579650374790253263829856048389982727810811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15843986057552623531772846808992338729879094675683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2263426579650374790253263829856048389982727810811875 + (8029511305328382213747252913281577864369795604 : Int) * 7) * (15843986057552623531772846808992338729879094675683125 : Int) = (2263482786229512088928760060626441361027778399381103 : Int) * 7 * 2263426579650374790253263829856048389982727810811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH4)) = N3.frac (2263482786229512088928760060626441361027778399381103) (15843986057552623531772846808992338729879094675683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15843986057552623531772846808992338729879094675683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15843986057552623531772846808992338729879094675683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2263482786229512088928760060626441361027778399381103 : Int) * 15843986057552623531772846808992338729879094675683125 = (2263482786229512088928760060626441361027778399381103 : Int) * 15843986057552623531772846808992338729879094675683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH4)) = q11EdgeS000G019082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 3 2 q11EdgeS000G019082P06LogH4 q11EdgeS000G019082P06LogH3 q11EdgeS000G019082P06LogH4_exact hBridge32
theorem q11EdgeS000G019082P06LogH2_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 2 4 = q11EdgeS000G019082P06LogH2 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH2 = N3.frac (15151999935852371434355253725711416039045895704506813781455917076159101661152) (75758271985853744317972539122608346314232782338116741362169435078947520203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P06LogH3 = N3.frac (2263482786229512088928760060626441361027778399381103) (15843986057552623531772846808992338729879094675683125) := rfl
  have hInt19 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15843986057552623531772846808992338729879094675683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152657967502445990209 : Int) * (2263482786229512088928760060626441361027778399381103 : Int) * (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) = (345538681622570760745901189746776199339236883465509022030060369597620527 : Int) * 4781515946218644547785025 * 15843986057552623531772846808992338729879094675683125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH3) = N3.frac (345538681622570760745901189746776199339236883465509022030060369597620527) (75758271985853744317972539122608346314232782338116741362169435078947520203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75758271985853744317972539122608346314232782338116741362169435078947520203125 + (345538681622570760745901189746776199339236883465509022030060369597620527 : Int) * 5) * (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) = (15151999935852371434355253725711416039045895704506813781455917076159101661152 : Int) * 5 * 75758271985853744317972539122608346314232782338116741362169435078947520203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH3)) = N3.frac (15151999935852371434355253725711416039045895704506813781455917076159101661152) (75758271985853744317972539122608346314232782338116741362169435078947520203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15151999935852371434355253725711416039045895704506813781455917076159101661152 : Int) * 75758271985853744317972539122608346314232782338116741362169435078947520203125 = (15151999935852371434355253725711416039045895704506813781455917076159101661152 : Int) * 75758271985853744317972539122608346314232782338116741362169435078947520203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH3)) = q11EdgeS000G019082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 2 3 q11EdgeS000G019082P06LogH3 q11EdgeS000G019082P06LogH2 q11EdgeS000G019082P06LogH3_exact hBridge32
theorem q11EdgeS000G019082P06LogH1_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 1 5 = q11EdgeS000G019082P06LogH1 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH1 = N3.frac (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143) (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P06LogH2 = N3.frac (15151999935852371434355253725711416039045895704506813781455917076159101661152) (75758271985853744317972539122608346314232782338116741362169435078947520203125) := rfl
  have hInt19 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75758271985853744317972539122608346314232782338116741362169435078947520203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152657967502445990209 : Int) * (15151999935852371434355253725711416039045895704506813781455917076159101661152 : Int) * (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) = (2313073513804415046713596235311771500908447972658022604372908315378218605150739098549413427660768 : Int) * 4781515946218644547785025 * 75758271985853744317972539122608346314232782338116741362169435078947520203125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH2) = N3.frac (2313073513804415046713596235311771500908447972658022604372908315378218605150739098549413427660768) (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 + (2313073513804415046713596235311771500908447972658022604372908315378218605150739098549413427660768 : Int) * 3) * (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) = (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143 : Int) * 3 * 362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH2)) = N3.frac (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143) (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143 : Int) * 362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 = (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143 : Int) * 362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH2)) = q11EdgeS000G019082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 1 4 q11EdgeS000G019082P06LogH2 q11EdgeS000G019082P06LogH1 q11EdgeS000G019082P06LogH2_exact hBridge32
theorem q11EdgeS000G019082P06LogH0_exact : hsum (q11EdgeS000G019082P06LogY ^ 2) 0 6 = q11EdgeS000G019082P06LogH0 := by
  have hBridge1 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt2 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge6 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge8 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P06LogH0 = N3.frac (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012) (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P06LogH1 = N3.frac (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143) (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125) := rfl
  have hInt19 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152657967502445990209 : Int) * (120748774926290103748218216931306119245605324237530166637593919803991088454044749770994012965705395143 : Int) * (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) = (18433262558657759874785575033669015244156154898536379548194666065572971130665682055567882878400939174226486301798254154887 : Int) * 4781515946218644547785025 * 362239385558328897999514510005212422422313247368672525844968640687027130706318797095686390656833203125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH1) = N3.frac (18433262558657759874785575033669015244156154898536379548194666065572971130665682055567882878400939174226486301798254154887) (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 + (18433262558657759874785575033669015244156154898536379548194666065572971130665682055567882878400939174226486301798254154887 : Int) * 1) * (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) = (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012 : Int) * 1 * 1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH1)) = N3.frac (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012) (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012 : Int) * 1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 = (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012 : Int) * 1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P06LogY ^ 2) * q11EdgeS000G019082P06LogH1)) = q11EdgeS000G019082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 0 5 q11EdgeS000G019082P06LogH1 q11EdgeS000G019082P06LogH0 q11EdgeS000G019082P06LogH1_exact hBridge32
theorem q11EdgeS000G019082P06LogP0_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P06LogP0 := by
  have hBridge1 : q11EdgeS000G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P06LogP1_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P06LogP1 := by
  have hBridge1 : q11EdgeS000G019082P06LogP1 = N3.frac (152657967502445990209) (4781515946218644547785025) := rfl
  have hBridge2 : q11EdgeS000G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt4 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge8 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge10 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (152657967502445990209 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 1 * 4781515946218644547785025 := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogP0 * (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152657967502445990209 : Int) * 4781515946218644547785025 = (152657967502445990209 : Int) * 4781515946218644547785025 := rfl
  have hBridge19 : (q11EdgeS000G019082P06LogP0 * (q11EdgeS000G019082P06LogY ^ 2)) = q11EdgeS000G019082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 0 q11EdgeS000G019082P06LogP0 q11EdgeS000G019082P06LogP1 q11EdgeS000G019082P06LogP0_exact hBridge19
theorem q11EdgeS000G019082P06LogP2_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P06LogP2 := by
  have hBridge1 : q11EdgeS000G019082P06LogP2 = N3.frac (23304455041977856037667663283102523863681) (22862894743943179699527917473293418080633614250625) := rfl
  have hBridge2 : q11EdgeS000G019082P06LogP1 = N3.frac (152657967502445990209) (4781515946218644547785025) := rfl
  have hBridge3 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt4 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge8 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge10 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge9.trans hBridge8
  have hInt11 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22862894743943179699527917473293418080633614250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152657967502445990209 : Int) * (152657967502445990209 : Int) * (22862894743943179699527917473293418080633614250625 : Int) = (23304455041977856037667663283102523863681 : Int) * 4781515946218644547785025 * 4781515946218644547785025 := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogP1 * (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (23304455041977856037667663283102523863681) (22862894743943179699527917473293418080633614250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22862894743943179699527917473293418080633614250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22862894743943179699527917473293418080633614250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23304455041977856037667663283102523863681 : Int) * 22862894743943179699527917473293418080633614250625 = (23304455041977856037667663283102523863681 : Int) * 22862894743943179699527917473293418080633614250625 := rfl
  have hBridge19 : (q11EdgeS000G019082P06LogP1 * (q11EdgeS000G019082P06LogY ^ 2)) = q11EdgeS000G019082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 1 q11EdgeS000G019082P06LogP1 q11EdgeS000G019082P06LogP2 q11EdgeS000G019082P06LogP1_exact hBridge19
theorem q11EdgeS000G019082P06LogP3_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P06LogP3 := by
  have hBridge1 : q11EdgeS000G019082P06LogP3 = N3.frac (3557610740460469151576707437135755026736166096881252576699329) (109319295794882747933582307536231379962817867731770189555800050618971890625) := rfl
  have hBridge2 : q11EdgeS000G019082P06LogP2 = N3.frac (23304455041977856037667663283102523863681) (22862894743943179699527917473293418080633614250625) := rfl
  have hBridge3 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt4 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge8 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge10 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge9.trans hBridge8
  have hInt11 : (22862894743943179699527917473293418080633614250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109319295794882747933582307536231379962817867731770189555800050618971890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23304455041977856037667663283102523863681 : Int) * (152657967502445990209 : Int) * (109319295794882747933582307536231379962817867731770189555800050618971890625 : Int) = (3557610740460469151576707437135755026736166096881252576699329 : Int) * 22862894743943179699527917473293418080633614250625 * 4781515946218644547785025 := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogP2 * (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (3557610740460469151576707437135755026736166096881252576699329) (109319295794882747933582307536231379962817867731770189555800050618971890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109319295794882747933582307536231379962817867731770189555800050618971890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109319295794882747933582307536231379962817867731770189555800050618971890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3557610740460469151576707437135755026736166096881252576699329 : Int) * 109319295794882747933582307536231379962817867731770189555800050618971890625 = (3557610740460469151576707437135755026736166096881252576699329 : Int) * 109319295794882747933582307536231379962817867731770189555800050618971890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P06LogP2 * (q11EdgeS000G019082P06LogY ^ 2)) = q11EdgeS000G019082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 2 q11EdgeS000G019082P06LogP2 q11EdgeS000G019082P06LogP3 q11EdgeS000G019082P06LogP2_exact hBridge19
theorem q11EdgeS000G019082P06LogP4_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P06LogP4 := by
  have hBridge1 : q11EdgeS000G019082P06LogP4 = N3.frac (543097624803567115814749125391581547263142814891519302712226712992070080270869761) (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625) := rfl
  have hBridge2 : q11EdgeS000G019082P06LogP3 = N3.frac (3557610740460469151576707437135755026736166096881252576699329) (109319295794882747933582307536231379962817867731770189555800050618971890625) := rfl
  have hBridge3 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt4 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge8 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge10 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge9.trans hBridge8
  have hInt11 : (109319295794882747933582307536231379962817867731770189555800050618971890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3557610740460469151576707437135755026736166096881252576699329 : Int) * (152657967502445990209 : Int) * (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 : Int) = (543097624803567115814749125391581547263142814891519302712226712992070080270869761 : Int) * 109319295794882747933582307536231379962817867731770189555800050618971890625 * 4781515946218644547785025 := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogP3 * (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (543097624803567115814749125391581547263142814891519302712226712992070080270869761) (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (543097624803567115814749125391581547263142814891519302712226712992070080270869761 : Int) * 522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 = (543097624803567115814749125391581547263142814891519302712226712992070080270869761 : Int) * 522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P06LogP3 * (q11EdgeS000G019082P06LogY ^ 2)) = q11EdgeS000G019082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 3 q11EdgeS000G019082P06LogP3 q11EdgeS000G019082P06LogP4 q11EdgeS000G019082P06LogP3_exact hBridge19
theorem q11EdgeS000G019082P06LogP5_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P06LogP5 := by
  have hBridge1 : q11EdgeS000G019082P06LogP5 = N3.frac (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049) (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625) := rfl
  have hBridge2 : q11EdgeS000G019082P06LogP4 = N3.frac (543097624803567115814749125391581547263142814891519302712226712992070080270869761) (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625) := rfl
  have hBridge3 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt4 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge8 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge10 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge9.trans hBridge8
  have hInt11 : (522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543097624803567115814749125391581547263142814891519302712226712992070080270869761 : Int) * (152657967502445990209 : Int) * (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 : Int) = (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049 : Int) * 522711956072624672437971875909397434952832968785963240757530506041886191495409519618595080312890625 * 4781515946218644547785025 := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogP4 * (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049) (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049 : Int) * 2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 = (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049 : Int) * 2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P06LogP4 * (q11EdgeS000G019082P06LogY ^ 2)) = q11EdgeS000G019082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 4 q11EdgeS000G019082P06LogP4 q11EdgeS000G019082P06LogP5 q11EdgeS000G019082P06LogP4_exact hBridge19
theorem q11EdgeS000G019082P06LogP6_exact : (q11EdgeS000G019082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P06LogP6 := by
  have hBridge1 : q11EdgeS000G019082P06LogP6 = N3.frac (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241) (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625) := rfl
  have hBridge2 : q11EdgeS000G019082P06LogP5 = N3.frac (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049) (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625) := rfl
  have hBridge3 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hInt4 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge8 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge10 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge9.trans hBridge8
  have hInt11 : (2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82908179557918554122917388718238726034195691539198787810859123016143875756279683682455159003320170049 : Int) * (152657967502445990209 : Int) * (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 : Int) = (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241 : Int) * 2499355553240394524592514094482453016366037885218602348852689008276011155960399558727112989108416385041434441886298837890625 * 4781515946218644547785025 := rfl
  have hBridge15 : (q11EdgeS000G019082P06LogP5 * (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241) (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241 : Int) * 11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 = (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241 : Int) * 11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P06LogP5 * (q11EdgeS000G019082P06LogY ^ 2)) = q11EdgeS000G019082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06LogY ^ 2) 5 q11EdgeS000G019082P06LogP5 q11EdgeS000G019082P06LogP6 q11EdgeS000G019082P06LogP5_exact hBridge19
def q11EdgeS000G019082P06LogPositive : QI := ⟨((749697956193 : Rat) / 1099511627776), ((749697956195 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P06LogPositive_exact : logPos q11EdgeS000G019082P06LogArgument q11EdgeS000G019082P06LogK = q11EdgeS000G019082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P06LogArgument q11EdgeS000G019082P06LogK q11EdgeS000G019082P06LogDown q11EdgeS000G019082P06LogUp q11EdgeS000G019082P06LogY q11EdgeS000G019082P06LogH0 q11EdgeS000G019082P06LogP6 q11EdgeS000G019082P06LogPositive
    q11EdgeS000G019082P06LogDown_exact q11EdgeS000G019082P06LogUp_exact q11EdgeS000G019082P06LogY_exact q11EdgeS000G019082P06LogH0_exact q11EdgeS000G019082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06LogDown = N3.frac (1087156144479) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P06LogUp = N3.frac (33973629515) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G019082P06LogY = N3.frac (-12355483297) (2186667772255) := rfl
  have hBridge7 : q11EdgeS000G019082P06LogH0 = N3.frac (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012) (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125) := rfl
  have hBridge8 : q11EdgeS000G019082P06LogP6 = N3.frac (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241) (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087156144479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087156144478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186667772255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186667772254 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12355483297 : Int) * 1 < (0 : Int) * 2186667772255 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12355483296 rfl
  have hBridge16 : q11EdgeS000G019082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082P06LogY) = N3.frac (12355483297) (2186667772255) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12355483297) (2186667772255))
  have hInt18 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12355483297 : Int) * (1732071831658152063302487053051373609356908410611389964134461677401341304051687559879944869335010955772888294713506892912358012 : Int) * (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) = (-21400584585256493632019965442534999513315884778867846259816770317218874847606824070759346158349575361363927050779547815673007102150125564 : Int) * 2186667772255 * 1732053398395593405542612267476339940341664254456491427754913482735275731080556894197889301452132554833714068227205094658203125 := rfl
  have hBridge22 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0) = N3.frac (-21400584585256493632019965442534999513315884778867846259816770317218874847606824070759346158349575361363927050779547815673007102150125564) (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21400584585256493632019965442534999513315884778867846259816770317218874847606824070759346158349575361363927050779547815673007102150125564 : Int) * (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) = (-42801169170512987264039930885069999026631769557735692519633540634437749695213648141518692316699150722727854101559095631346014204300251128 : Int) * 1 * 3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) = N3.frac (-42801169170512987264039930885069999026631769557735692519633540634437749695213648141518692316699150722727854101559095631346014204300251128) (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26132228986251915921947672716088569818873651398875857489647739288151152931322857383862614959821555080347906663893919478993795806647804857582814134280823974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12355483297 : Int) * (12656594180639687598387996463937846611490308751235309586364392523167023719301996341541692559889085295438374741932069050241 : Int) * (26132228986251915921947672716088569818873651398875857489647739288151152931322857383862614959821555080347906663893919478993795806647804857582814134280823974609375 : Int) = (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * 2186667772255 * 11950708433089068855362432331110951030397478637246088445643395495432438778353013333468837789130319447594472163262544794738872149065263883886962890625 := rfl
  have hBridge32 : ((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) = N3.frac (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577) (26132228986251915921947672716088569818873651398875857489647739288151152931322857383862614959821555080347906663893919478993795806647804857582814134280823974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186667772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12355483297 : Int) * (-12355483297 : Int) * (4781515946218644547785025 : Int) = (152657967502445990209 : Int) * 2186667772255 * 2186667772255 := rfl
  have hBridge37 : (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) = N3.frac (152657967502445990209) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082P06LogY ^ 2) = (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogY) := pow_two q11EdgeS000G019082P06LogY
  have hBridge39 : (q11EdgeS000G019082P06LogY ^ 2) = N3.frac (152657967502445990209) (4781515946218644547785025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4781515946218644547785025 - (152657967502445990209 : Int) * 1) * (4781515946218644547785025 : Int) = (4781363288251142101794816 : Int) * 1 * 4781515946218644547785025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2)) = N3.frac (4781363288251142101794816) (4781515946218644547785025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26132228986251915921947672716088569818873651398875857489647739288151152931322857383862614959821555080347906663893919478993795806647804857582814134280823974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4781515946218644547785025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26131394670731854848922387576262527183306660493332563550507897156202206267209047278687918572942310600069113322633855147372302461848052528091118121779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4781363288251142101794816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * 4781515946218644547785025 * (26131394670731854848922387576262527183306660493332563550507897156202206267209047278687918572942310600069113322633855147372302461848052528091118121779200000000000 : Int) = (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * 26132228986251915921947672716088569818873651398875857489647739288151152931322857383862614959821555080347906663893919478993795806647804857582814134280823974609375 * (4781363288251142101794816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))) = N3.frac (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577) (26131394670731854848922387576262527183306660493332563550507897156202206267209047278687918572942310600069113322633855147372302461848052528091118121779200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26131394670731854848922387576262527183306660493332563550507897156202206267209047278687918572942310600069113322633855147372302461848052528091118121779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * (13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 : Int) = (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * 1 * 26131394670731854848922387576262527183306660493332563550507897156202206267209047278687918572942310600069113322633855147372302461848052528091118121779200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2)))) = N3.frac (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577) (13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G019082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G019082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G019082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((33973629515 : Int) * 1099511627776 - (1087156144479 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G019082P06LogUp - q11EdgeS000G019082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087156144479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087156144479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087156144479 : Int) = (1 : Int) * 1099511627776 * (1087156144479 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082P06LogUp - q11EdgeS000G019082P06LogDown) / q11EdgeS000G019082P06LogDown) = N3.frac (1) (1087156144479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (603635216893905847010107153011664377934383857395982218016732424308270964772528992137690919034967374861596517752842053904300186868690013398904828613099520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42801169170512987264039930885069999026631769557735692519633540634437749695213648141518692316699150722727854101559095631346014204300251128 : Int) * 13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 - (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * 3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875) * (603635216893905847010107153011664377934383857395982218016732424308270964772528992137690919034967374861596517752842053904300186868690013398904828613099520000000000 : Int) = (-6821597965537246167208340042045969919797985948509675521821167970695007923551127034695062585454022312481695874307181132804283470621971839426948807005288759080539 : Int) * 3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 * 13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) = N3.frac (-6821597965537246167208340042045969919797985948509675521821167970695007923551127034695062585454022312481695874307181132804283470621971839426948807005288759080539) (603635216893905847010107153011664377934383857395982218016732424308270964772528992137690919034967374861596517752842053904300186868690013398904828613099520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (603635216893905847010107153011664377934383857395982218016732424308270964772528992137690919034967374861596517752842053904300186868690013398904828613099520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6821597965537246167208340042045969919797985948509675521821167970695007923551127034695062585454022312481695874307181132804283470621971839426948807005288759080539 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 603635216893905847010107153011664377934383857395982218016732424308270964772528992137690919034967374861596517752842053904300186868690013398904828613099520000000000) * (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 : Int) = (20096994663631086873633539049392461663638465984163229422825457603181428290869043110137618319305880707606578245276958750004602457785971791270786041828886459715352866494833 : Int) * 603635216893905847010107153011664377934383857395982218016732424308270964772528992137690919034967374861596517752842053904300186868690013398904828613099520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogK : Rat) * L2.lo)) = N3.frac (20096994663631086873633539049392461663638465984163229422825457603181428290869043110137618319305880707606578245276958750004602457785971791270786041828886459715352866494833) (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42801169170512987264039930885069999026631769557735692519633540634437749695213648141518692316699150722727854101559095631346014204300251128 : Int) * 13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 + (156378337995801060897180934435479126654416558053260795710949230775541847105038632296673489652818765540397149416768364658903329324577 : Int) * 3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875) * (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 : Int) = (-34107989827686230836041700137983057444929839608050785899914483339134589797149147555016768308969778199880631250472753444419147673446376166587759562613105647448121 : Int) * 3787425346096394223306632736395722448267986578851541566152340941423008786785087807780480333929432830197199173538035641521239428005029296875 * 13065697335365927424461193788131263591653330246666281775253948578101103133604523639343959286471155300034556661316927573686151230924026264045559060889600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) = N3.frac (-34107989827686230836041700137983057444929839608050785899914483339134589797149147555016768308969778199880631250472753444419147673446376166587759562613105647448121) (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087156144479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34107989827686230836041700137983057444929839608050785899914483339134589797149147555016768308969778199880631250472753444419147673446376166587759562613105647448121 : Int) * 1087156144479 + (1 : Int) * 3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000) * (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 : Int) = (-34107989824910018697797349084735004780148593002465027316459030109769866614684520450391686433359239980122026761508368730837222691274027915679198947598705647448121 : Int) * 3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 * 1087156144479 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogUp - q11EdgeS000G019082P06LogDown) / q11EdgeS000G019082P06LogDown)) = N3.frac (-34107989824910018697797349084735004780148593002465027316459030109769866614684520450391686433359239980122026761508368730837222691274027915679198947598705647448121) (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34107989824910018697797349084735004780148593002465027316459030109769866614684520450391686433359239980122026761508368730837222691274027915679198947598705647448121 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000) * (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 : Int) = (20096994663658198320325555916677270004008503801596253565230913941371712315216257727760909152487262705096567573452763181718393251248862822042046256885245719626965153048207 : Int) * 3018176084469529235050535765058321889671919286979911090083662121541354823862644960688454595174836874307982588764210269521500934343450066994524143065497600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogUp - q11EdgeS000G019082P06LogDown) / q11EdgeS000G019082P06LogDown)) + ((q11EdgeS000G019082P06LogK : Rat) * L2.hi)) = N3.frac (20096994663658198320325555916677270004008503801596253565230913941371712315216257727760909152487262705096567573452763181718393251248862822042046256885245719626965153048207) (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749697956193 : Int) * 29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 ≤ (20096994663631086873633539049392461663638465984163229422825457603181428290869043110137618319305880707606578245276958750004602457785971791270786041828886459715352866494833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24392968873850408816556358223545741103812949618566386723235446560429492486207316664478057538660719228204825668556827228739036990663630762721978752681479857961443323281408 rfl
  have hInt115 : (20096994663631086873633539049392461663638465984163229422825457603181428290869043110137618319305880707606578245276958750004602457785971791270786041828886459715352866494833 : Int) * 1099511627776 < ((749697956193 : Int)+1) * 29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081406951047337619484030107101933600014387168346807515862816345247800715576325529745131867343547122459066799843663684556870571284123797771421081942520142038556676718591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogK : Rat) * L2.lo))) = N3.frac (749697956193) 1099511627776 := root129_rdn_cert (749697956193 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749697956195 : Int)-1) * 29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 < (20096994663658198320325555916677270004008503801596253565230913941371712315216257727760909152487262705096567573452763181718393251248862822042046256885245719626965153048207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24727943932654378673283749609339401224448297506182919071832725292526159319029594831375460850136965364988324612021088983349066522934699977713972363724966930863046768197631 rfl
  have hInt119 : (20096994663658198320325555916677270004008503801596253565230913941371712315216257727760909152487262705096567573452763181718393251248862822042046256885245719626965153048207 : Int) * 1099511627776 ≤ (749697956195 : Int) * 29474375824897746436040388330647674703827336786913194239098262905677293201783642194223189406004266350663892468400490913295907561947754560493399834624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4746431892243367762756638721308273479379039280730275167265537613151133882754047362847728555867300985675567856379401929946841039013054582779427470899033069136953231802368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogUp - q11EdgeS000G019082P06LogDown) / q11EdgeS000G019082P06LogDown)) + ((q11EdgeS000G019082P06LogK : Rat) * L2.hi))) = N3.frac (749697956195) 1099511627776 := root129_rup_cert (749697956195 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082P06LogPositive.lo = N3.frac (749697956193) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082P06LogPositive.hi = N3.frac (749697956195) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749697956193 : Int) * 1099511627776 = (749697956193 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogK : Rat) * L2.lo))) = q11EdgeS000G019082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749697956195 : Int) * 1099511627776 = (749697956195 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082P06LogY * q11EdgeS000G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P06LogY) * q11EdgeS000G019082P06LogP6) / ((1 : Rat) - (q11EdgeS000G019082P06LogY ^ 2))))) + ((q11EdgeS000G019082P06LogUp - q11EdgeS000G019082P06LogDown) / q11EdgeS000G019082P06LogDown)) + ((q11EdgeS000G019082P06LogK : Rat) * L2.hi))) = q11EdgeS000G019082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082P06LogValue : QI := ⟨((749697956193 : Rat) / 1099511627776), ((749697956195 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082P06LogValue_exact : logI q11EdgeS000G019082P06LogArgument = q11EdgeS000G019082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P06LogArgument q11EdgeS000G019082P06LogK q11EdgeS000G019082P06LogPositive q11EdgeS000G019082P06LogValue q11EdgeS000G019082P06LogK_exact q11EdgeS000G019082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06LogArgument = N3.frac (193204145332148219405578760070826790829601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (193204145332148219405578760070826790829601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193204145332148219405578760070826790829600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P06LogPositive.lo = N3.frac (749697956193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082P06LogPositive.hi = N3.frac (749697956195) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082P06LogValue.lo = N3.frac (749697956193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082P06LogValue.hi = N3.frac (749697956195) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749697956193 : Int) * 1099511627776 = (749697956193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082P06LogPositive.lo = q11EdgeS000G019082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749697956195 : Int) * 1099511627776 = (749697956195 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082P06LogPositive.hi = q11EdgeS000G019082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P06AtanMagnitude : Rat := ((439419584970261894801 : Rat) / 10703909412500000000)
def q11EdgeS000G019082P06AtanReduced : Rat := ((10703909412500000000 : Rat) / 439419584970261894801)
def q11EdgeS000G019082P06AtanRatio : Rat := ((10703909412500000000 : Rat) / 439419584970261894801)
def q11EdgeS000G019082P06AtanDown : Rat := ((3347902911 : Rat) / 137438953472)
def q11EdgeS000G019082P06AtanUp : Rat := ((26783223289 : Rat) / 1099511627776)
def q11EdgeS000G019082P06AtanIndex : Nat := 0
theorem q11EdgeS000G019082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P06AtanArgument = q11EdgeS000G019082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P06AtanArgument = N3.frac (439419584970261894801) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (439419584970261894801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439419584970261894801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P06AtanMagnitude = N3.frac (439419584970261894801) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439419584970261894801 : Int) * 10703909412500000000 = (439419584970261894801 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082P06AtanArgument = q11EdgeS000G019082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P06AtanMagnitude = q11EdgeS000G019082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P06AtanMagnitude = N3.frac (439419584970261894801) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (439419584970261894801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428715675557761894800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (439419584970261894801 : Int) = (10703909412500000000 : Int) * 1 * (439419584970261894801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P06AtanMagnitude) = N3.frac (10703909412500000000) (439419584970261894801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P06AtanReduced = N3.frac (10703909412500000000) (439419584970261894801) := rfl
  have hInt14 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 439419584970261894801 = (10703909412500000000 : Int) * 439419584970261894801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P06AtanMagnitude) = q11EdgeS000G019082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P06AtanIndex_exact : atIdx q11EdgeS000G019082P06AtanReduced = q11EdgeS000G019082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P06AtanReduced = N3.frac (10703909412500000000) (439419584970261894801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (439419584970261894801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439419584970261894800 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 439419584970261894801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353788309670261894800 rfl
  have hBridge13 : q11EdgeS000G019082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P06AtanIndex]
theorem q11EdgeS000G019082P06AtanRatio_exact : (q11EdgeS000G019082P06AtanReduced - (q11EdgeS000G019082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P06AtanReduced * ((q11EdgeS000G019082P06AtanIndex : Rat) / 4)) = q11EdgeS000G019082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P06AtanReduced = N3.frac (10703909412500000000) (439419584970261894801) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 439419584970261894801) * (439419584970261894801 : Int) = (10703909412500000000 : Int) * 439419584970261894801 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P06AtanReduced - ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (439419584970261894801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 439419584970261894801 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P06AtanReduced * ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P06AtanReduced * ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (439419584970261894801 : Int) = (10703909412500000000 : Int) * 439419584970261894801 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P06AtanReduced - ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P06AtanReduced * ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (439419584970261894801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P06AtanRatio = N3.frac (10703909412500000000) (439419584970261894801) := rfl
  have hInt35 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (439419584970261894801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 439419584970261894801 = (10703909412500000000 : Int) * 439419584970261894801 := rfl
  have hBridge38 : ((q11EdgeS000G019082P06AtanReduced - ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P06AtanReduced * ((q11EdgeS000G019082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P06AtanDown_exact : rdn q11EdgeS000G019082P06AtanRatio = q11EdgeS000G019082P06AtanDown := by
  have hBridge1 : q11EdgeS000G019082P06AtanRatio = N3.frac (10703909412500000000) (439419584970261894801) := rfl
  have hInt2 : 0 < (439419584970261894801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26783223288 : Int) * 439419584970261894801 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325909673306850674312 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((26783223288 : Int)+1) * 439419584970261894801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113509911663411220488 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P06AtanRatio) = N3.frac (26783223288) 1099511627776 := root129_rdn_cert (26783223288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26783223288 : Int) * 137438953472 = (3347902911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P06AtanRatio) = q11EdgeS000G019082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P06AtanUp_exact : rup q11EdgeS000G019082P06AtanRatio = q11EdgeS000G019082P06AtanUp := by
  have hBridge1 : q11EdgeS000G019082P06AtanRatio = N3.frac (10703909412500000000) (439419584970261894801) := rfl
  have hInt2 : 0 < (439419584970261894801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26783223289 : Int)-1) * 439419584970261894801 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325909673306850674311 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (26783223289 : Int) * 439419584970261894801 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113509911663411220489 rfl
  have hBridge5 : (rup q11EdgeS000G019082P06AtanRatio) = N3.frac (26783223289) 1099511627776 := root129_rup_cert (26783223289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P06AtanUp = N3.frac (26783223289) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26783223289 : Int) * 1099511627776 = (26783223289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P06AtanRatio) = q11EdgeS000G019082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P06AtanH0 : Rat := ((925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G019082P06AtanH1 : Rat := ((48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G019082P06AtanH2 : Rat := ((518759112758572317294127798637804012446743383817939366036959888572253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G019082P06AtanH3 : Rat := ((3923120637511353036169277951693026431159643911 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G019082P06AtanH4 : Rat := ((207683249161151048937335 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G019082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P06AtanP1 : Rat := ((11208453901482273921 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G019082P06AtanP2 : Rat := ((125629438861653207823598619776876714241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G019082P06AtanP3 : Rat := ((1408111774149925698612416938775664340020581182251603608961 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G019082P06AtanP4 : Rat := ((15782755908693861241998046032987047712120430153136781341827895487892372206081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G019082P06AtanP5 : Rat := ((176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G019082P06AtanP6 : Rat := ((1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G019082P06AtanH6_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 6 0 = q11EdgeS000G019082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P06AtanH5_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 5 1 = q11EdgeS000G019082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11208453901482273921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH6)) = q11EdgeS000G019082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P06AtanDown ^ 2) 5 0 q11EdgeS000G019082P06AtanH6 q11EdgeS000G019082P06AtanH5 q11EdgeS000G019082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f82e1bb988fbe48f : q11EdgeS000G019082P06AtanH4 = N3.frac (207683249161151048937335) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanH4_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 4 2 = q11EdgeS000G019082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH4 = N3.frac (207683249161151048937335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f82e1bb988fbe48f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11208453901482273921 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-11208453901482273921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH5) = N3.frac (-11208453901482273921) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-11208453901482273921 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207683249161151048937335 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH5)) = N3.frac (207683249161151048937335) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207683249161151048937335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207683249161151048937335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH5)) = q11EdgeS000G019082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P06AtanDown ^ 2) 4 1 q11EdgeS000G019082P06AtanH5 q11EdgeS000G019082P06AtanH4 q11EdgeS000G019082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b50583b8fd6a92e : q11EdgeS000G019082P06AtanH3 = N3.frac (3923120637511353036169277951693026431159643911) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanH3_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 3 3 = q11EdgeS000G019082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH3 = N3.frac (3923120637511353036169277951693026431159643911) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6b50583b8fd6a92e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P06AtanH4 = N3.frac (207683249161151048937335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f82e1bb988fbe48f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11208453901482273921 : Int) * (207683249161151048937335 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-258645347148090963001209184726456270415615 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH4) = N3.frac (-258645347148090963001209184726456270415615) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-258645347148090963001209184726456270415615 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3923120637511353036169277951693026431159643911 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH4)) = N3.frac (3923120637511353036169277951693026431159643911) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3923120637511353036169277951693026431159643911 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3923120637511353036169277951693026431159643911 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH4)) = q11EdgeS000G019082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P06AtanDown ^ 2) 3 2 q11EdgeS000G019082P06AtanH4 q11EdgeS000G019082P06AtanH3 q11EdgeS000G019082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c14cddbed95c47c6 : q11EdgeS000G019082P06AtanH2 = N3.frac (518759112758572317294127798637804012446743383817939366036959888572253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanH2_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 2 4 = q11EdgeS000G019082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH2 = N3.frac (518759112758572317294127798637804012446743383817939366036959888572253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c14cddbed95c47c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P06AtanH3 = N3.frac (3923120637511353036169277951693026431159643911) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6b50583b8fd6a92e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11208453901482273921 : Int) * (3923120637511353036169277951693026431159643911 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-43972116815499750642448357464775604154329263193330844856921745031 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH3) = N3.frac (-43972116815499750642448357464775604154329263193330844856921745031) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-43972116815499750642448357464775604154329263193330844856921745031 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518759112758572317294127798637804012446743383817939366036959888572253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH3)) = N3.frac (518759112758572317294127798637804012446743383817939366036959888572253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518759112758572317294127798637804012446743383817939366036959888572253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518759112758572317294127798637804012446743383817939366036959888572253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH3)) = q11EdgeS000G019082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P06AtanDown ^ 2) 2 3 q11EdgeS000G019082P06AtanH3 q11EdgeS000G019082P06AtanH2 q11EdgeS000G019082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f4b3f92cf62e71d : q11EdgeS000G019082P06AtanH1 = N3.frac (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanH1_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 1 5 = q11EdgeS000G019082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH1 = N3.frac (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1f4b3f92cf62e71d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P06AtanH2 = N3.frac (518759112758572317294127798637804012446743383817939366036959888572253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c14cddbed95c47c6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11208453901482273921 : Int) * (518759112758572317294127798637804012446743383817939366036959888572253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-5814487601328302752330534286857931993106305635012346496433115541447093334590416546114013 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH2) = N3.frac (-5814487601328302752330534286857931993106305635012346496433115541447093334590416546114013) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-5814487601328302752330534286857931993106305635012346496433115541447093334590416546114013 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH2)) = N3.frac (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH2)) = q11EdgeS000G019082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P06AtanDown ^ 2) 1 4 q11EdgeS000G019082P06AtanH2 q11EdgeS000G019082P06AtanH1 q11EdgeS000G019082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_83224a1f029cb30b : q11EdgeS000G019082P06AtanH0 = N3.frac (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanH0_exact : hsum (-q11EdgeS000G019082P06AtanDown ^ 2) 0 6 = q11EdgeS000G019082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge8 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (-11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P06AtanH0 = N3.frac (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83224a1f029cb30b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P06AtanH1 = N3.frac (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1f4b3f92cf62e71d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11208453901482273921 : Int) * (48998734717744586542577482774490088204321639305681553991442830215965458745551518242899657321 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-183066686438266418957050066475635469494508752249471797144076090524481684244474139878627400553877302455585008547 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH1) = N3.frac (-183066686438266418957050066475635469494508752249471797144076090524481684244474139878627400553877302455585008547) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-183066686438266418957050066475635469494508752249471797144076090524481684244474139878627400553877302455585008547 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH1)) = N3.frac (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P06AtanDown ^ 2)) * q11EdgeS000G019082P06AtanH1)) = q11EdgeS000G019082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P06AtanDown ^ 2) 0 5 q11EdgeS000G019082P06AtanH1 q11EdgeS000G019082P06AtanH0 q11EdgeS000G019082P06AtanH1_exact hBridge33
theorem q11EdgeS000G019082P06AtanP0_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd821092a1398413 : q11EdgeS000G019082P06AtanP1 = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanP1_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP1 = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bd821092a1398413
  have hBridge2 : q11EdgeS000G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge10 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11208453901482273921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06AtanP0 * (q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11208453901482273921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (11208453901482273921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P06AtanP0 * (q11EdgeS000G019082P06AtanDown ^ 2)) = q11EdgeS000G019082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06AtanDown ^ 2) 0 q11EdgeS000G019082P06AtanP0 q11EdgeS000G019082P06AtanP1 q11EdgeS000G019082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f9970d483d5051e : q11EdgeS000G019082P06AtanP2 = N3.frac (125629438861653207823598619776876714241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanP2_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP2 = N3.frac (125629438861653207823598619776876714241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8f9970d483d5051e
  have hBridge2 : q11EdgeS000G019082P06AtanP1 = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bd821092a1398413
  have hBridge3 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge10 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11208453901482273921 : Int) * (11208453901482273921 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (125629438861653207823598619776876714241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06AtanP1 * (q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (125629438861653207823598619776876714241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125629438861653207823598619776876714241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (125629438861653207823598619776876714241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P06AtanP1 * (q11EdgeS000G019082P06AtanDown ^ 2)) = q11EdgeS000G019082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06AtanDown ^ 2) 1 q11EdgeS000G019082P06AtanP1 q11EdgeS000G019082P06AtanP2 q11EdgeS000G019082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ad4fcea04925acb : q11EdgeS000G019082P06AtanP3 = N3.frac (1408111774149925698612416938775664340020581182251603608961) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanP3_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP3 = N3.frac (1408111774149925698612416938775664340020581182251603608961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5ad4fcea04925acb
  have hBridge2 : q11EdgeS000G019082P06AtanP2 = N3.frac (125629438861653207823598619776876714241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8f9970d483d5051e
  have hBridge3 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge10 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125629438861653207823598619776876714241 : Int) * (11208453901482273921 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1408111774149925698612416938775664340020581182251603608961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06AtanP2 * (q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (1408111774149925698612416938775664340020581182251603608961) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1408111774149925698612416938775664340020581182251603608961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1408111774149925698612416938775664340020581182251603608961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P06AtanP2 * (q11EdgeS000G019082P06AtanDown ^ 2)) = q11EdgeS000G019082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06AtanDown ^ 2) 2 q11EdgeS000G019082P06AtanP2 q11EdgeS000G019082P06AtanP3 q11EdgeS000G019082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ddf0b727fe693f25 : q11EdgeS000G019082P06AtanP4 = N3.frac (15782755908693861241998046032987047712120430153136781341827895487892372206081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanP4_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP4 = N3.frac (15782755908693861241998046032987047712120430153136781341827895487892372206081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ddf0b727fe693f25
  have hBridge2 : q11EdgeS000G019082P06AtanP3 = N3.frac (1408111774149925698612416938775664340020581182251603608961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5ad4fcea04925acb
  have hBridge3 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge10 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1408111774149925698612416938775664340020581182251603608961 : Int) * (11208453901482273921 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (15782755908693861241998046032987047712120430153136781341827895487892372206081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06AtanP3 * (q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (15782755908693861241998046032987047712120430153136781341827895487892372206081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15782755908693861241998046032987047712120430153136781341827895487892372206081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (15782755908693861241998046032987047712120430153136781341827895487892372206081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P06AtanP3 * (q11EdgeS000G019082P06AtanDown ^ 2)) = q11EdgeS000G019082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06AtanDown ^ 2) 3 q11EdgeS000G019082P06AtanP3 q11EdgeS000G019082P06AtanP4 q11EdgeS000G019082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f3f3fd2ec8c9cd2f : q11EdgeS000G019082P06AtanP5 = N3.frac (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanP5_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP5 = N3.frac (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f3f3fd2ec8c9cd2f
  have hBridge2 : q11EdgeS000G019082P06AtanP4 = N3.frac (15782755908693861241998046032987047712120430153136781341827895487892372206081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ddf0b727fe693f25
  have hBridge3 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge10 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15782755908693861241998046032987047712120430153136781341827895487892372206081 : Int) * (11208453901482273921 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06AtanP4 * (q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P06AtanP4 * (q11EdgeS000G019082P06AtanDown ^ 2)) = q11EdgeS000G019082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06AtanDown ^ 2) 4 q11EdgeS000G019082P06AtanP4 q11EdgeS000G019082P06AtanP5 q11EdgeS000G019082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_adce4278190ead37 : q11EdgeS000G019082P06AtanP6 = N3.frac (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanP6_exact : (q11EdgeS000G019082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P06AtanP6 = N3.frac (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_adce4278190ead37
  have hBridge2 : q11EdgeS000G019082P06AtanP5 = N3.frac (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f3f3fd2ec8c9cd2f
  have hBridge3 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3347902911 : Int) * (3347902911 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11208453901482273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P06AtanDown ^ 2) = (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanDown) := pow_two q11EdgeS000G019082P06AtanDown
  have hBridge10 : (q11EdgeS000G019082P06AtanDown ^ 2) = N3.frac (11208453901482273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176900292040942120428897410542619577146056519174062383291554795638930537985516622741799103913601 : Int) * (11208453901482273921 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P06AtanP5 * (q11EdgeS000G019082P06AtanDown ^ 2)) = N3.frac (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P06AtanP5 * (q11EdgeS000G019082P06AtanDown ^ 2)) = q11EdgeS000G019082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P06AtanDown ^ 2) 5 q11EdgeS000G019082P06AtanP5 q11EdgeS000G019082P06AtanP6 q11EdgeS000G019082P06AtanP5_exact hBridge19
def q11EdgeS000G019082P06AtanSeries : QI := ⟨((761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Rat) / (5005 * 2 ^ 481)), ((761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G019082P06AtanShifted : QI := ⟨((761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Rat) / (5005 * 2 ^ 481)), ((761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G019082P06AtanPositive : QI := ⟨((921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821 : Rat) / (95462799072265625 * 2 ^ 481)), ((921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G019082P06AtanValue : QI := ⟨((1700330898463 : Rat) / 1099511627776), ((1700330898465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d70ce9e9434ef8d4 : q11EdgeS000G019082P06AtanSeries.lo = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4f6302f3397bca3 : q11EdgeS000G019082P06AtanSeries.hi = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanSeries_exact : atser q11EdgeS000G019082P06AtanRatio = q11EdgeS000G019082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P06AtanRatio q11EdgeS000G019082P06AtanDown q11EdgeS000G019082P06AtanUp q11EdgeS000G019082P06AtanH0 q11EdgeS000G019082P06AtanP6 q11EdgeS000G019082P06AtanSeries
    q11EdgeS000G019082P06AtanDown_exact q11EdgeS000G019082P06AtanUp_exact q11EdgeS000G019082P06AtanH0_exact q11EdgeS000G019082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06AtanDown = N3.frac (3347902911) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G019082P06AtanUp = N3.frac (26783223289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P06AtanH0 = N3.frac (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83224a1f029cb30b
  have hBridge7 : q11EdgeS000G019082P06AtanP6 = N3.frac (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_adce4278190ead37
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3347902911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3347902911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3347902911 : Int) * (925706361146317745344191780411752594203094579329366554030498316526333604376938758611250065722657336180854459929693 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3099175021212974476568776358582779288744342067345106714024744096679111682250675611223330412381825814455388268865952050036323 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanH0) = N3.frac (3099175021212974476568776358582779288744342067345106714024744096679111682250675611223330412381825814455388268865952050036323) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3347902911 : Int) * (1982778768499651358905117223278521482110823520184591485211271316623051793430933202471578024879070719846199799499521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) = N3.frac (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) / (13 : Rat)) = N3.frac (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3099175021212974476568776358582779288744342067345106714024744096679111682250675611223330412381825814455388268865952050036323 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanH0) - ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) / (13 : Rat))) = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3099175021212974476568776358582779288744342067345106714024744096679111682250675611223330412381825814455388268865952050036323 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (6638150810928977886963547724610399033734860487833261090684628690933117788931191946001148464256271285947957781032062699005631 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (761042892725594563516800899059304070718574768414392339347913088096920233335052742385614635045043260338570880875997301875549615322314040933765317951 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanH0) + ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) / (13 : Rat))) = N3.frac (761042892725594563516800899059304070718574768414392339347913088096920233335052742385614635045043260338570880875997301875549615322314040933765317951) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26783223289 : Int) * 137438953472 - (3347902911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G019082P06AtanUp - q11EdgeS000G019082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((761042892725594563516800899059304070718574768414392339347913088096920233335052742385614635045043260338570880875997301875549615322314040933765317951 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanH0) + ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P06AtanUp - q11EdgeS000G019082P06AtanDown)) = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P06AtanSeries.lo = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d70ce9e9434ef8d4
  have hBridge52 : q11EdgeS000G019082P06AtanSeries.hi = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b4f6302f3397bca3
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanH0) - ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) / (13 : Rat))) = q11EdgeS000G019082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanH0) + ((q11EdgeS000G019082P06AtanDown * q11EdgeS000G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P06AtanUp - q11EdgeS000G019082P06AtanDown)) = q11EdgeS000G019082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4f8ec77506b4a3f : q11EdgeS000G019082P06AtanShifted.lo = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dc1039ad10d8921 : q11EdgeS000G019082P06AtanShifted.hi = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanShifted_exact : atanS q11EdgeS000G019082P06AtanReduced = q11EdgeS000G019082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P06AtanReduced q11EdgeS000G019082P06AtanRatio q11EdgeS000G019082P06AtanIndex q11EdgeS000G019082P06AtanSeries q11EdgeS000G019082P06AtanShifted
    q11EdgeS000G019082P06AtanIndex_exact q11EdgeS000G019082P06AtanRatio_exact q11EdgeS000G019082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06AtanSeries.lo = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d70ce9e9434ef8d4
  have hBridge5 : q11EdgeS000G019082P06AtanSeries.hi = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b4f6302f3397bca3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P06AtanSeries.lo) = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P06AtanSeries.hi) = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P06AtanShifted.lo = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4f8ec77506b4a3f
  have hBridge17 : q11EdgeS000G019082P06AtanShifted.hi = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5dc1039ad10d8921
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P06AtanSeries.lo) = q11EdgeS000G019082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P06AtanSeries.hi) = q11EdgeS000G019082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ba8084ececf34510 : q11EdgeS000G019082P06AtanPositive.lo = N3.frac (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daec9b967a964fad : q11EdgeS000G019082P06AtanPositive.hi = N3.frac (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P06AtanPositive_exact : atanP q11EdgeS000G019082P06AtanMagnitude = q11EdgeS000G019082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P06AtanMagnitude q11EdgeS000G019082P06AtanReduced q11EdgeS000G019082P06AtanShifted q11EdgeS000G019082P06AtanPositive
    q11EdgeS000G019082P06AtanReduced_exact q11EdgeS000G019082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06AtanMagnitude = N3.frac (439419584970261894801) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (439419584970261894801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428715675557761894800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P06AtanShifted.lo = N3.frac (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4f8ec77506b4a3f
  have hBridge24 : q11EdgeS000G019082P06AtanShifted.hi = N3.frac (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5dc1039ad10d8921
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (761042892754015093322265840365549114925445570714704644115413298188395689951451958299736171031352527594995776544994305161794632670418265005259195711 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P06AtanShifted.hi) = N3.frac (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (761042892725594563511689522934888757745612836666442332091937245521288622295225578293596134347566242540149996558519972985369687830919352655530982081 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P06AtanShifted.lo) = N3.frac (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P06AtanPositive.lo = N3.frac (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba8084ececf34510
  have hBridge46 : q11EdgeS000G019082P06AtanPositive.hi = N3.frac (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_daec9b967a964fad
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P06AtanShifted.hi) = q11EdgeS000G019082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P06AtanShifted.lo) = q11EdgeS000G019082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P06AtanValue_exact : atanI q11EdgeS000G019082P06AtanArgument = q11EdgeS000G019082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P06AtanArgument q11EdgeS000G019082P06AtanMagnitude q11EdgeS000G019082P06AtanPositive q11EdgeS000G019082P06AtanValue
    q11EdgeS000G019082P06AtanMagnitude_exact q11EdgeS000G019082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06AtanArgument = N3.frac (439419584970261894801) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (439419584970261894801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439419584970261894801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P06AtanPositive.lo = N3.frac (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba8084ececf34510
  have hBridge10 : q11EdgeS000G019082P06AtanPositive.hi = N3.frac (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_daec9b967a964fad
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1700330898463 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 461126759177346541320849399957966199246754654268476176188149857763848863945685187250137611069616155654180031629623528893312014117792367872380308599329765873156096 rfl
  have hInt13 : (921712970332005739136446974195099462586869130257519629646461249249925835087227682489532286847193373448750781684145125940915383460118782516427186625667634788077821 : Int) * 1099511627776 < ((1700330898463 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134894950048557584581894669527308968610290851409249829749429510176099620581632887117466913383843672366104002727929577322802683082022919449014891400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P06AtanPositive.lo) = N3.frac (1700330898463) 1099511627776 := root129_rdn_cert (1700330898463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1700330898465 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 461126762561203866445585636159899696661949941806177366368967555590579691708962945198370068807709061954072245304647252689333178318775781059233987045711621990121471 rfl
  have hInt17 : (921712970332547817726207179127769593666742819439789875878039950072898874213752172575809102113072347492441789306764795003205084592742937824686108912898095502028547 : Int) * 1099511627776 ≤ (1700330898465 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134894946664700259457158433325375471195095563871548639568611812349368792818355129169234455645750766066211789052905853526781518881039506262161212954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G019082P06AtanPositive.hi) = N3.frac (1700330898465) 1099511627776 := root129_rup_cert (1700330898465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P06AtanValue.lo = N3.frac (1700330898463) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G019082P06AtanValue.hi = N3.frac (1700330898465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700330898463 : Int) * 1099511627776 = (1700330898463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P06AtanPositive.lo) = q11EdgeS000G019082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700330898465 : Int) * 1099511627776 = (1700330898465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P06AtanPositive.hi) = q11EdgeS000G019082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P06 : EV := ⟨⟨((-960523580339 : Rat) / 1099511627776), ((-960523580337 : Rat) / 1099511627776)⟩, ⟨((749697956193 : Rat) / 2199023255552), ((749697956195 : Rat) / 2199023255552)⟩, ⟨((1700330898463 : Rat) / 1099511627776), ((1700330898465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G019082P06AtU_exact : edge q11EdgeS000G019082P06U q11EdgeS000G019082Y = q11EdgeS000G019082P06 := by
  refine q11Edge082_exact q11EdgeS000G019082P06U q11EdgeS000G019082Y q11EdgeS000G019082P06LogArgument q11EdgeS000G019082P06AtanArgument q11EdgeS000G019082P06LogValue q11EdgeS000G019082P06AtanValue q11EdgeS000G019082P06
    q11EdgeS000G019082P06LogArgument_exact q11EdgeS000G019082P06AtanArgument_exact q11EdgeS000G019082P06LogValue_exact q11EdgeS000G019082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P06U = N3.frac (439419584970261894801) (312569913953867245000) := rfl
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
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (439419584970261894801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439419584970261894801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P06LogValue.lo = N3.frac (749697956193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082P06LogValue.hi = N3.frac (749697956195) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749697956193 : Int) * (2199023255552 : Int) = (749697956193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) = N3.frac (749697956193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749697956195 : Int) * (2199023255552 : Int) = (749697956195 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) = N3.frac (749697956195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P06AtanValue.lo = N3.frac (1700330898463) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G019082P06AtanValue.hi = N3.frac (1700330898465) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749697956193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449325299359 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449325299359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (439419584970261894801 : Int) * (-1449325299359 : Int) * (687348509770441661440317194240000 : Int) = (-636861921531232357795089890732559 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636861921531232357795089890732559) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (1700330898463 : Int) * (2147964093032630192000991232 : Int) = (113751174427641796768671875 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.lo) = N3.frac (113751174427641796768671875) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (52872962290033973956947476480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636861921531232357795089890732559 : Int) * 2147964093032630192000991232 + (113751174427641796768671875 : Int) * 687348509770441661440317194240000) * (52872962290033973956947476480000 : Int) = (-46189349670337460217624222364043 : Int) * 687348509770441661440317194240000 * 2147964093032630192000991232 := rfl
  have hBridge57 : ((q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.lo)) = N3.frac (-46189349670337460217624222364043) (52872962290033973956947476480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749697956195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449325299357 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449325299357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (52872962290033973956947476480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (439419584970261894801 : Int) * (-1449325299357 : Int) * (52872962290033973956947476480000 : Int) = (-48989378579257962971165335918689 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) - (1 : Rat))) = N3.frac (-48989378579257962971165335918689) (52872962290033973956947476480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (1700330898465 : Int) * (2147964093032630192000991232 : Int) = (113751174427775595636328125 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.hi) = N3.frac (113751174427775595636328125) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (52872962290033973956947476480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48989378579257962971165335918689 : Int) * 2147964093032630192000991232 + (113751174427775595636328125 : Int) * 52872962290033973956947476480000) * (687348509770441661440317194240000 : Int) = (-600461545713465328021524366942957 : Int) * 52872962290033973956947476480000 * 2147964093032630192000991232 := rfl
  have hBridge77 : ((q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.hi)) = N3.frac (-600461545713465328021524366942957) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (52872962290033973956947476480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-960523580339 : Int) * 52872962290033973956947476480000 ≤ (-46189349670337460217624222364043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4775335965821216965491144261632 rfl
  have hInt80 : (-46189349670337460217624222364043 : Int) * 1099511627776 < ((-960523580339 : Int)+1) * 52872962290033973956947476480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48097626324212756991456332218367 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.lo))) = N3.frac (-960523580339) 1099511627776 := root129_rdn_cert (-960523580339 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-960523580337 : Int)-1) * 687348509770441661440317194240000 < (-600461545713465328021524366942957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388101035526667051488814844346367 rfl
  have hInt84 : (-600461545713465328021524366942957 : Int) * 1099511627776 ≤ (-960523580337 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299247474243774609951502349893632 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.hi))) = N3.frac (-960523580337) 1099511627776 := root129_rup_cert (-960523580337 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P06.g.lo = N3.frac (-960523580339) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-960523580339 : Int) * 1099511627776 = (-960523580339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.lo))) = q11EdgeS000G019082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P06.g.hi = N3.frac (-960523580337) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-960523580337 : Int) * 1099511627776 = (-960523580337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P06AtanValue.hi))) = q11EdgeS000G019082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P06.l.lo = N3.frac (749697956193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749697956193 : Int) * 2199023255552 = (749697956193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.lo) = q11EdgeS000G019082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P06.l.hi = N3.frac (749697956195) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749697956195 : Int) * 2199023255552 = (749697956195 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P06LogValue.hi) = q11EdgeS000G019082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P06.a.lo = N3.frac (1700330898463) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700330898463 : Int) * 1099511627776 = (1700330898463 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G019082P06AtanValue.lo = q11EdgeS000G019082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P06.a.hi = N3.frac (1700330898465) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700330898465 : Int) * 1099511627776 = (1700330898465 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G019082P06AtanValue.hi = q11EdgeS000G019082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P06_exact : edge (q11EdgeS000G019082X - pinnedEdge 6) q11EdgeS000G019082Y = q11EdgeS000G019082P06 := by
  rw [q11EdgeS000G019082P06U_exact]
  exact q11EdgeS000G019082P06AtU_exact

end Li2Lean.P0.Q11Data
end
