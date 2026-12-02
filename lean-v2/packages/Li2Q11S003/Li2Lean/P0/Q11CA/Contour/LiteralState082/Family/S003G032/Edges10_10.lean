/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082F01U : Rat := ((4951917236413492266181 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082F01LogArgument : Rat := ((24856171750979358326460388445623498956324761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082F01AtanArgument : Rat := ((4951917236413492266181 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082F01U_exact : q11EdgeS003G032082X + frequencyEdge 1 = q11EdgeS003G032082F01U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 2 + (3 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (4951917236413492266181 : Int) * 1301057368805372845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G032082X + frequencyEdge 1) = N3.frac (4951917236413492266181) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082F01U = N3.frac (4951917236413492266181) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4951917236413492266181 : Int) * 1301057368805372845000 = (4951917236413492266181 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X + frequencyEdge 1) = q11EdgeS003G032082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082F01LogArgument_exact : q11EdgeS003G032082F01U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082F01LogArgument := by
  have hBridge1 : q11EdgeS003G032082F01U = N3.frac (4951917236413492266181) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4951917236413492266181 : Int) * (4951917236413492266181 : Int) * (1692750276922759972597369339463394025000000 : Int) = (24521484316289038655879763445623498956324761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082F01U * q11EdgeS003G032082F01U) = N3.frac (24521484316289038655879763445623498956324761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01U ^ 2) = (q11EdgeS003G032082F01U * q11EdgeS003G032082F01U) := pow_two q11EdgeS003G032082F01U
  have hBridge8 : (q11EdgeS003G032082F01U ^ 2) = N3.frac (24521484316289038655879763445623498956324761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24521484316289038655879763445623498956324761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (24856171750979358326460388445623498956324761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082F01U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (24856171750979358326460388445623498956324761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082F01LogArgument = N3.frac (24856171750979358326460388445623498956324761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24856171750979358326460388445623498956324761 : Int) * 1692750276922759972597369339463394025000000 = (24856171750979358326460388445623498956324761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082F01U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082F01AtanArgument_exact : q11EdgeS003G032082F01U / q11EdgeS003G032082Y = q11EdgeS003G032082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G032082F01U = N3.frac (4951917236413492266181) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4951917236413492266181 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (4951917236413492266181 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082F01U / q11EdgeS003G032082Y) = N3.frac (4951917236413492266181) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082F01AtanArgument = N3.frac (4951917236413492266181) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4951917236413492266181 : Int) * 578521766825000000000 = (4951917236413492266181 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082F01U / q11EdgeS003G032082Y) = q11EdgeS003G032082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082F01LogK : Int := 4
def q11EdgeS003G032082F01LogDown : Rat := ((1009069760421 : Rat) / 1099511627776)
def q11EdgeS003G032082F01LogUp : Rat := ((504534880211 : Rat) / 549755813888)
def q11EdgeS003G032082F01LogY : Rat := ((-90441867355 : Rat) / 2108581388197)
theorem q11EdgeS003G032082F01LogK_exact : logRed q11EdgeS003G032082F01LogArgument = q11EdgeS003G032082F01LogK := by
  have hBridge1 : q11EdgeS003G032082F01LogArgument = N3.frac (24856171750979358326460388445623498956324761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-377513265871611857564501086741045067283159 : Int) * 24856171750979358326460388445623498956324761 + (5543366143667798846905820955010757803608238 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082F01LogArgument.num = (24856171750979358326460388445623498956324761 : Int) ∧ q11EdgeS003G032082F01LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-377513265871611857564501086741045067283159) (5543366143667798846905820955010757803608238) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24856171750979358326460388445623498956324761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24856171750979358326460388445623498956324761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24856171750979358326460388445623498956324761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27084004430764159561557909431414304400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24856171750979358326460388445623498956324761 : Int) * 1 * (27084004430764159561557909431414304400000000 : Int) = (24856171750979358326460388445623498956324761 : Int) * 1692750276922759972597369339463394025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082F01LogArgument / pow2z (4 : Int)) = N3.frac (24856171750979358326460388445623498956324761) (27084004430764159561557909431414304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27084004430764159561557909431414304400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27084004430764159561557909431414304399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24856171750979358326460388445623498956324761 : Int) * 3 ≤ (4 : Int) * 27084004430764159561557909431414304400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33767502470118563266850472388786720731025717 rfl
  have hBridge42 : (q11EdgeS003G032082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27084004430764159561557909431414304400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27084004430764159561557909431414304399999999 rfl
  have hInt45 : (2 : Int) * 27084004430764159561557909431414304400000000 ≤ (24856171750979358326460388445623498956324761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20400506391409755856265346474041888068974283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G032082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24856171750979358326460388445623498956324761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G032082F01LogDown_exact : rdn (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK) = q11EdgeS003G032082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogArgument = N3.frac (24856171750979358326460388445623498956324761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27084004430764159561557909431414304400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24856171750979358326460388445623498956324761 : Int) * 1 * (27084004430764159561557909431414304400000000 : Int) = (24856171750979358326460388445623498956324761 : Int) * 1692750276922759972597369339463394025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK) = N3.frac (24856171750979358326460388445623498956324761) (27084004430764159561557909431414304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27084004430764159561557909431414304400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1009069760421 : Int) * 27084004430764159561557909431414304400000000 ≤ (24856171750979358326460388445623498956324761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6649424967784840757907328604908945204161536 rfl
  have hInt18 : (24856171750979358326460388445623498956324761 : Int) * 1099511627776 < ((1009069760421 : Int)+1) * 27084004430764159561557909431414304400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20434579462979318803650580826505359195838463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK)) = N3.frac (1009069760421) 1099511627776 := root129_rdn_cert (1009069760421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F01LogDown = N3.frac (1009069760421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1009069760421 : Int) * 1099511627776 = (1009069760421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK)) = q11EdgeS003G032082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F01LogUp_exact : rup (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK) = q11EdgeS003G032082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogArgument = N3.frac (24856171750979358326460388445623498956324761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27084004430764159561557909431414304400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24856171750979358326460388445623498956324761 : Int) * 1 * (27084004430764159561557909431414304400000000 : Int) = (24856171750979358326460388445623498956324761 : Int) * 1692750276922759972597369339463394025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK) = N3.frac (24856171750979358326460388445623498956324761) (27084004430764159561557909431414304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27084004430764159561557909431414304400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1009069760422 : Int)-1) * 27084004430764159561557909431414304400000000 < (24856171750979358326460388445623498956324761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6649424967784840757907328604908945204161535 rfl
  have hInt18 : (24856171750979358326460388445623498956324761 : Int) * 1099511627776 ≤ (1009069760422 : Int) * 27084004430764159561557909431414304400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20434579462979318803650580826505359195838464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK)) = N3.frac (1009069760422) 1099511627776 := root129_rup_cert (1009069760422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F01LogUp = N3.frac (504534880211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1009069760422 : Int) * 549755813888 = (504534880211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082F01LogArgument / pow2z q11EdgeS003G032082F01LogK)) = q11EdgeS003G032082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F01LogY_exact : logCoordinate q11EdgeS003G032082F01LogDown = q11EdgeS003G032082F01LogY := by
  have hBridge1 : q11EdgeS003G032082F01LogDown = N3.frac (1009069760421) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1009069760421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-90441867355 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082F01LogDown - (1 : Rat)) = N3.frac (-90441867355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1009069760421 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2108581388197 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082F01LogDown + (1 : Rat)) = N3.frac (2108581388197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90441867355 : Int) * 1099511627776 * (2108581388197 : Int) = (-90441867355 : Int) * 1099511627776 * (2108581388197 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082F01LogDown - (1 : Rat)) / (q11EdgeS003G032082F01LogDown + (1 : Rat))) = N3.frac (-90441867355) (2108581388197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082F01LogDown = ((q11EdgeS003G032082F01LogDown - (1 : Rat)) / (q11EdgeS003G032082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082F01LogDown = N3.frac (-90441867355) (2108581388197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt23 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90441867355 : Int) * 2108581388197 = (-90441867355 : Int) * 2108581388197 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082F01LogDown = q11EdgeS003G032082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082F01LogH0 : Rat := ((172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676 : Rat) / 172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851)
def q11EdgeS003G032082F01LogH1 : Rat := ((12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593 : Rat) / 38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739)
def q11EdgeS003G032082F01LogH2 : Rat := ((8712615700628449620950676462438834414287885708128133380734525310595166644896 : Rat) / 43505825323854529605997761737384747760559776410150528040661031186960339538855)
def q11EdgeS003G032082F01LogH3 : Rat := ((1959830888586850788220427475029953485154630632088319 : Rat) / 13699184345403670318266578206128602758090109252895333)
def q11EdgeS003G032082F01LogH4 : Rat := ((48980887759494598452283124 : Rat) / 440165431594427973480170091)
def q11EdgeS003G032082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F01LogP1 : Rat := ((8179731370659414696025 : Rat) / 4446115470650787610910809)
def q11EdgeS003G032082F01LogP2 : Rat := ((66908005296149747050264241349833743150800625 : Rat) / 19767942778360274629533301884745458525382553034481)
def q11EdgeS003G032082F01LogP3 : Rat := ((547289509869162348138611057312516848240754366352179369869755015625 : Rat) / 87890556209807130517167195429060096485979346283132379880123295327192605129)
def q11EdgeS003G032082F01LogP4 : Rat := ((4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625 : Rat) / 390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361)
def q11EdgeS003G032082F01LogP5 : Rat := ((36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625 : Rat) / 1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049)
def q11EdgeS003G032082F01LogP6 : Rat := ((299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625 : Rat) / 7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641)
theorem q11EdgeS003G032082F01LogH6_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 6 0 = q11EdgeS003G032082F01LogH6 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082F01LogH5_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 5 1 = q11EdgeS003G032082F01LogH5 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8179731370659414696025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4446115470650787610910809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH6)) = q11EdgeS003G032082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 5 0 q11EdgeS003G032082F01LogH6 q11EdgeS003G032082F01LogH5 q11EdgeS003G032082F01LogH6_exact hBridge32
theorem q11EdgeS003G032082F01LogH4_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 4 2 = q11EdgeS003G032082F01LogH4 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH4 = N3.frac (48980887759494598452283124) (440165431594427973480170091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48907270177158663720018899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8179731370659414696025 : Int) * (1 : Int) * (48907270177158663720018899 : Int) = (8179731370659414696025 : Int) * 4446115470650787610910809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH5) = N3.frac (8179731370659414696025) (48907270177158663720018899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48907270177158663720018899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (440165431594427973480170091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48907270177158663720018899 + (8179731370659414696025 : Int) * 9) * (440165431594427973480170091 : Int) = (48980887759494598452283124 : Int) * 9 * 48907270177158663720018899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH5)) = N3.frac (48980887759494598452283124) (440165431594427973480170091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440165431594427973480170091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (440165431594427973480170091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48980887759494598452283124 : Int) * 440165431594427973480170091 = (48980887759494598452283124 : Int) * 440165431594427973480170091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH5)) = q11EdgeS003G032082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 4 1 q11EdgeS003G032082F01LogH5 q11EdgeS003G032082F01LogH4 q11EdgeS003G032082F01LogH5_exact hBridge32
theorem q11EdgeS003G032082F01LogH3_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 3 3 = q11EdgeS003G032082F01LogH3 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH3 = N3.frac (1959830888586850788220427475029953485154630632088319) (13699184345403670318266578206128602758090109252895333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F01LogH4 = N3.frac (48980887759494598452283124) (440165431594427973480170091) := rfl
  have hInt19 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (440165431594427973480170091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1957026335057667188323796886589800394012872750413619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8179731370659414696025 : Int) * (48980887759494598452283124 : Int) * (1957026335057667188323796886589800394012872750413619 : Int) = (400650504169085699518655491450441591679697382100 : Int) * 4446115470650787610910809 * 440165431594427973480170091 := rfl
  have hBridge23 : ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH4) = N3.frac (400650504169085699518655491450441591679697382100) (1957026335057667188323796886589800394012872750413619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1957026335057667188323796886589800394012872750413619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13699184345403670318266578206128602758090109252895333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1957026335057667188323796886589800394012872750413619 + (400650504169085699518655491450441591679697382100 : Int) * 7) * (13699184345403670318266578206128602758090109252895333 : Int) = (1959830888586850788220427475029953485154630632088319 : Int) * 7 * 1957026335057667188323796886589800394012872750413619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH4)) = N3.frac (1959830888586850788220427475029953485154630632088319) (13699184345403670318266578206128602758090109252895333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13699184345403670318266578206128602758090109252895333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13699184345403670318266578206128602758090109252895333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1959830888586850788220427475029953485154630632088319 : Int) * 13699184345403670318266578206128602758090109252895333 = (1959830888586850788220427475029953485154630632088319 : Int) * 13699184345403670318266578206128602758090109252895333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH4)) = q11EdgeS003G032082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 3 2 q11EdgeS003G032082F01LogH4 q11EdgeS003G032082F01LogH3 q11EdgeS003G032082F01LogH4_exact hBridge32
theorem q11EdgeS003G032082F01LogH2_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 2 4 = q11EdgeS003G032082F01LogH2 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH2 = N3.frac (8712615700628449620950676462438834414287885708128133380734525310595166644896) (43505825323854529605997761737384747760559776410150528040661031186960339538855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F01LogH3 = N3.frac (1959830888586850788220427475029953485154630632088319) (13699184345403670318266578206128602758090109252895333) := rfl
  have hInt19 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13699184345403670318266578206128602758090109252895333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8701165064770905921199552347476949552111955282030105608132206237392067907771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8179731370659414696025 : Int) * (1959830888586850788220427475029953485154630632088319 : Int) * (8701165064770905921199552347476949552111955282030105608132206237392067907771 : Int) = (2290127171508739950224822992376972435186085219605554520463814640619747425 : Int) * 4446115470650787610910809 * 13699184345403670318266578206128602758090109252895333 := rfl
  have hBridge23 : ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH3) = N3.frac (2290127171508739950224822992376972435186085219605554520463814640619747425) (8701165064770905921199552347476949552111955282030105608132206237392067907771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8701165064770905921199552347476949552111955282030105608132206237392067907771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43505825323854529605997761737384747760559776410150528040661031186960339538855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8701165064770905921199552347476949552111955282030105608132206237392067907771 + (2290127171508739950224822992376972435186085219605554520463814640619747425 : Int) * 5) * (43505825323854529605997761737384747760559776410150528040661031186960339538855 : Int) = (8712615700628449620950676462438834414287885708128133380734525310595166644896 : Int) * 5 * 8701165064770905921199552347476949552111955282030105608132206237392067907771 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH3)) = N3.frac (8712615700628449620950676462438834414287885708128133380734525310595166644896) (43505825323854529605997761737384747760559776410150528040661031186960339538855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43505825323854529605997761737384747760559776410150528040661031186960339538855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43505825323854529605997761737384747760559776410150528040661031186960339538855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8712615700628449620950676462438834414287885708128133380734525310595166644896 : Int) * 43505825323854529605997761737384747760559776410150528040661031186960339538855 = (8712615700628449620950676462438834414287885708128133380734525310595166644896 : Int) * 43505825323854529605997761737384747760559776410150528040661031186960339538855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH3)) = q11EdgeS003G032082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 2 3 q11EdgeS003G032082F01LogH3 q11EdgeS003G032082F01LogH2 q11EdgeS003G032082F01LogH3_exact hBridge32
theorem q11EdgeS003G032082F01LogH1_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 1 5 = q11EdgeS003G032082F01LogH1 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH1 = N3.frac (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593) (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F01LogH2 = N3.frac (8712615700628449620950676462438834414287885708128133380734525310595166644896) (43505825323854529605997761737384747760559776410150528040661031186960339538855) := rfl
  have hInt19 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43505825323854529605997761737384747760559776410150528040661031186960339538855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8179731370659414696025 : Int) * (8712615700628449620950676462438834414287885708128133380734525310595166644896 : Int) * (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) = (14253371193386056982553481798159555471156684252640662333000721054028398114908448422499662991547680 : Int) * 4446115470650787610910809 * 43505825323854529605997761737384747760559776410150528040661031186960339538855 := rfl
  have hBridge23 : ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH2) = N3.frac (14253371193386056982553481798159555471156684252640662333000721054028398114908448422499662991547680) (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 + (14253371193386056982553481798159555471156684252640662333000721054028398114908448422499662991547680 : Int) * 3) * (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) = (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593 : Int) * 3 * 38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH2)) = N3.frac (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593) (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593 : Int) * 38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 = (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593 : Int) * 38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH2)) = q11EdgeS003G032082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 1 4 q11EdgeS003G032082F01LogH2 q11EdgeS003G032082F01LogH1 q11EdgeS003G032082F01LogH2_exact hBridge32
theorem q11EdgeS003G032082F01LogH0_exact : hsum (q11EdgeS003G032082F01LogY ^ 2) 0 6 = q11EdgeS003G032082F01LogH0 := by
  have hBridge1 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt2 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge6 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge8 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F01LogH0 = N3.frac (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676) (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F01LogH1 = N3.frac (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593) (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739) := rfl
  have hInt19 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8179731370659414696025 : Int) * (12909714906914748472583481202685929531644754069100943437359382791898654764824221600055440161764546593 : Int) * (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) = (105598000010360053727963286172053395351309446190614230853926253848518664273034125222158059579301133518006267729245044392825 : Int) * 4446115470650787610910809 * 38686384607164087246802783162663309928520792154544908325079146212533879100127939454898821496318996739 := rfl
  have hBridge23 : ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH1) = N3.frac (105598000010360053727963286172053395351309446190614230853926253848518664273034125222158059579301133518006267729245044392825) (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 + (105598000010360053727963286172053395351309446190614230853926253848518664273034125222158059579301133518006267729245044392825 : Int) * 1) * (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) = (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676 : Int) * 1 * 172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH1)) = N3.frac (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676) (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676 : Int) * 172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 = (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676 : Int) * 172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F01LogY ^ 2) * q11EdgeS003G032082F01LogH1)) = q11EdgeS003G032082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 0 5 q11EdgeS003G032082F01LogH1 q11EdgeS003G032082F01LogH0 q11EdgeS003G032082F01LogH1_exact hBridge32
theorem q11EdgeS003G032082F01LogP0_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F01LogP0 := by
  have hBridge1 : q11EdgeS003G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082F01LogP1_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F01LogP1 := by
  have hBridge1 : q11EdgeS003G032082F01LogP1 = N3.frac (8179731370659414696025) (4446115470650787610910809) := rfl
  have hBridge2 : q11EdgeS003G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt4 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge8 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge10 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8179731370659414696025 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 1 * 4446115470650787610910809 := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogP0 * (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8179731370659414696025 : Int) * 4446115470650787610910809 = (8179731370659414696025 : Int) * 4446115470650787610910809 := rfl
  have hBridge19 : (q11EdgeS003G032082F01LogP0 * (q11EdgeS003G032082F01LogY ^ 2)) = q11EdgeS003G032082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 0 q11EdgeS003G032082F01LogP0 q11EdgeS003G032082F01LogP1 q11EdgeS003G032082F01LogP0_exact hBridge19
theorem q11EdgeS003G032082F01LogP2_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F01LogP2 := by
  have hBridge1 : q11EdgeS003G032082F01LogP2 = N3.frac (66908005296149747050264241349833743150800625) (19767942778360274629533301884745458525382553034481) := rfl
  have hBridge2 : q11EdgeS003G032082F01LogP1 = N3.frac (8179731370659414696025) (4446115470650787610910809) := rfl
  have hBridge3 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt4 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge8 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge10 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge9.trans hBridge8
  have hInt11 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19767942778360274629533301884745458525382553034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8179731370659414696025 : Int) * (8179731370659414696025 : Int) * (19767942778360274629533301884745458525382553034481 : Int) = (66908005296149747050264241349833743150800625 : Int) * 4446115470650787610910809 * 4446115470650787610910809 := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogP1 * (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (66908005296149747050264241349833743150800625) (19767942778360274629533301884745458525382553034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19767942778360274629533301884745458525382553034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19767942778360274629533301884745458525382553034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66908005296149747050264241349833743150800625 : Int) * 19767942778360274629533301884745458525382553034481 = (66908005296149747050264241349833743150800625 : Int) * 19767942778360274629533301884745458525382553034481 := rfl
  have hBridge19 : (q11EdgeS003G032082F01LogP1 * (q11EdgeS003G032082F01LogY ^ 2)) = q11EdgeS003G032082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 1 q11EdgeS003G032082F01LogP1 q11EdgeS003G032082F01LogP2 q11EdgeS003G032082F01LogP1_exact hBridge19
theorem q11EdgeS003G032082F01LogP3_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F01LogP3 := by
  have hBridge1 : q11EdgeS003G032082F01LogP3 = N3.frac (547289509869162348138611057312516848240754366352179369869755015625) (87890556209807130517167195429060096485979346283132379880123295327192605129) := rfl
  have hBridge2 : q11EdgeS003G032082F01LogP2 = N3.frac (66908005296149747050264241349833743150800625) (19767942778360274629533301884745458525382553034481) := rfl
  have hBridge3 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt4 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge8 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge10 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge9.trans hBridge8
  have hInt11 : (19767942778360274629533301884745458525382553034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87890556209807130517167195429060096485979346283132379880123295327192605129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66908005296149747050264241349833743150800625 : Int) * (8179731370659414696025 : Int) * (87890556209807130517167195429060096485979346283132379880123295327192605129 : Int) = (547289509869162348138611057312516848240754366352179369869755015625 : Int) * 19767942778360274629533301884745458525382553034481 * 4446115470650787610910809 := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogP2 * (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (547289509869162348138611057312516848240754366352179369869755015625) (87890556209807130517167195429060096485979346283132379880123295327192605129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87890556209807130517167195429060096485979346283132379880123295327192605129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87890556209807130517167195429060096485979346283132379880123295327192605129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (547289509869162348138611057312516848240754366352179369869755015625 : Int) * 87890556209807130517167195429060096485979346283132379880123295327192605129 = (547289509869162348138611057312516848240754366352179369869755015625 : Int) * 87890556209807130517167195429060096485979346283132379880123295327192605129 := rfl
  have hBridge19 : (q11EdgeS003G032082F01LogP2 * (q11EdgeS003G032082F01LogY ^ 2)) = q11EdgeS003G032082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 2 q11EdgeS003G032082F01LogP2 q11EdgeS003G032082F01LogP3 q11EdgeS003G032082F01LogP2_exact hBridge19
theorem q11EdgeS003G032082F01LogP4_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F01LogP4 := by
  have hBridge1 : q11EdgeS003G032082F01LogP4 = N3.frac (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625) (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361) := rfl
  have hBridge2 : q11EdgeS003G032082F01LogP3 = N3.frac (547289509869162348138611057312516848240754366352179369869755015625) (87890556209807130517167195429060096485979346283132379880123295327192605129) := rfl
  have hBridge3 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt4 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge8 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge10 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge9.trans hBridge8
  have hInt11 : (87890556209807130517167195429060096485979346283132379880123295327192605129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (547289509869162348138611057312516848240754366352179369869755015625 : Int) * (8179731370659414696025 : Int) * (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 : Int) = (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625 : Int) * 87890556209807130517167195429060096485979346283132379880123295327192605129 * 4446115470650787610910809 := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogP3 * (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625) (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625 : Int) * 390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 = (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625 : Int) * 390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 := rfl
  have hBridge19 : (q11EdgeS003G032082F01LogP3 * (q11EdgeS003G032082F01LogY ^ 2)) = q11EdgeS003G032082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 3 q11EdgeS003G032082F01LogP3 q11EdgeS003G032082F01LogP4 q11EdgeS003G032082F01LogP3_exact hBridge19
theorem q11EdgeS003G032082F01LogP5_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F01LogP5 := by
  have hBridge1 : q11EdgeS003G032082F01LogP5 = N3.frac (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625) (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049) := rfl
  have hBridge2 : q11EdgeS003G032082F01LogP4 = N3.frac (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625) (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361) := rfl
  have hBridge3 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt4 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge8 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge10 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge9.trans hBridge8
  have hInt11 : (390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4476681172709602600480302901047259392131864953825762156095281762801593203719578500390625 : Int) * (8179731370659414696025 : Int) * (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 : Int) = (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625 : Int) * 390771561688526133806088718814780908368896890449948568940193396086200798991191307625240621174939361 * 4446115470650787610910809 := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogP4 * (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625) (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625 : Int) * 1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 = (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625 : Int) * 1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 := rfl
  have hBridge19 : (q11EdgeS003G032082F01LogP4 * (q11EdgeS003G032082F01LogY ^ 2)) = q11EdgeS003G032082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 4 q11EdgeS003G032082F01LogP4 q11EdgeS003G032082F01LogP5 q11EdgeS003G032082F01LogP4_exact hBridge19
theorem q11EdgeS003G032082F01LogP6_exact : (q11EdgeS003G032082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F01LogP6 := by
  have hBridge1 : q11EdgeS003G032082F01LogP6 = N3.frac (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625) (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641) := rfl
  have hBridge2 : q11EdgeS003G032082F01LogP5 = N3.frac (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625) (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049) := rfl
  have hBridge3 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hInt4 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge8 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge10 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge9.trans hBridge8
  have hInt11 : (1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36618049424853113646085453831192541958842151145634148227614778557152609838998375677639204322582459328134765625 : Int) * (8179731370659414696025 : Int) * (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 : Int) = (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625 : Int) * 1737415485913724656057702775287046941530828091390406783112275824828030725225666645413555553948880552490206633571842554453049 * 4446115470650787610910809 := rfl
  have hBridge15 : (q11EdgeS003G032082F01LogP5 * (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625) (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625 : Int) * 7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 = (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625 : Int) * 7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 := rfl
  have hBridge19 : (q11EdgeS003G032082F01LogP5 * (q11EdgeS003G032082F01LogY ^ 2)) = q11EdgeS003G032082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01LogY ^ 2) 5 q11EdgeS003G032082F01LogP5 q11EdgeS003G032082F01LogP6 q11EdgeS003G032082F01LogP5_exact hBridge19
def q11EdgeS003G032082F01LogPositive : QI := ⟨((738528626855 : Rat) / 274877906944), ((1477057253711 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082F01LogPositive_exact : logPos q11EdgeS003G032082F01LogArgument q11EdgeS003G032082F01LogK = q11EdgeS003G032082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082F01LogArgument q11EdgeS003G032082F01LogK q11EdgeS003G032082F01LogDown q11EdgeS003G032082F01LogUp q11EdgeS003G032082F01LogY q11EdgeS003G032082F01LogH0 q11EdgeS003G032082F01LogP6 q11EdgeS003G032082F01LogPositive
    q11EdgeS003G032082F01LogDown_exact q11EdgeS003G032082F01LogUp_exact q11EdgeS003G032082F01LogY_exact q11EdgeS003G032082F01LogH0_exact q11EdgeS003G032082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01LogDown = N3.frac (1009069760421) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F01LogUp = N3.frac (504534880211) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G032082F01LogY = N3.frac (-90441867355) (2108581388197) := rfl
  have hBridge7 : q11EdgeS003G032082F01LogH0 = N3.frac (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676) (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851) := rfl
  have hBridge8 : q11EdgeS003G032082F01LogP6 = N3.frac (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625) (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1009069760421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009069760420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2108581388197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2108581388196 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90441867355 : Int) * 1 < (0 : Int) * 2108581388197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90441867354 rfl
  have hBridge16 : q11EdgeS003G032082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082F01LogY) = N3.frac (90441867355) (2108581388197) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90441867355) (2108581388197))
  have hInt18 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90441867355 : Int) * (172109731105469101003440538039589700606903290493840885758969232911823560461614032021164157900518475830048462991341657935244676 : Int) * (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) = (-15565925471145553948004266540006403440913710396156989834288403864537246866433118853264851321518967276748016613084548740465182166261951980 : Int) * 2108581388197 * 172004133105458740949712574753417647211551981047650271528115306657975041797340997895941999840939174696530456723612412890851851 := rfl
  have hBridge22 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0) = N3.frac (-15565925471145553948004266540006403440913710396156989834288403864537246866433118853264851321518967276748016613084548740465182166261951980) (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15565925471145553948004266540006403440913710396156989834288403864537246866433118853264851321518967276748016613084548740465182166261951980 : Int) * (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) = (-31131850942291107896008533080012806881827420792313979668576807729074493732866237706529702643037934553496033226169097480930364332523903960 : Int) * 1 * 362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) = N3.frac (-31131850942291107896008533080012806881827420792313979668576807729074493732866237706529702643037934553496033226169097480930364332523903960) (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16288263806192114978731635141839297036627676546263132399606405059928213422753246595504305599751419709841647393234501849034077410793642190597043575241462067716277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90441867355 : Int) * (299525807612827951263578206418900538940052394323262035959305951798916932290488139215948945227206551286091644431269068454843994140625 : Int) * (16288263806192114978731635141839297036627676546263132399606405059928213422753246595504305599751419709841647393234501849034077410793642190597043575241462067716277 : Int) = (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * 2108581388197 * 7724749870869266751855816718289131148835084809134538700674000702075548854481477321648186039754006905807947894487597608359436340593760961101717106641 := rfl
  have hBridge32 : ((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) = N3.frac (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875) (16288263806192114978731635141839297036627676546263132399606405059928213422753246595504305599751419709841647393234501849034077410793642190597043575241462067716277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2108581388197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90441867355 : Int) * (-90441867355 : Int) * (4446115470650787610910809 : Int) = (8179731370659414696025 : Int) * 2108581388197 * 2108581388197 := rfl
  have hBridge37 : (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) = N3.frac (8179731370659414696025) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082F01LogY ^ 2) = (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogY) := pow_two q11EdgeS003G032082F01LogY
  have hBridge39 : (q11EdgeS003G032082F01LogY ^ 2) = N3.frac (8179731370659414696025) (4446115470650787610910809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4446115470650787610910809 - (8179731370659414696025 : Int) * 1) * (4446115470650787610910809 : Int) = (4437935739280128196214784 : Int) * 1 * 4446115470650787610910809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2)) = N3.frac (4437935739280128196214784) (4446115470650787610910809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16288263806192114978731635141839297036627676546263132399606405059928213422753246595504305599751419709841647393234501849034077410793642190597043575241462067716277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4446115470650787610910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16258297507901264636063371047420760096248670675331203952427555728942574647160308159222099681014350348434181399125971877431422427473169756473886566275217937661952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4437935739280128196214784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * 4446115470650787610910809 * (16258297507901264636063371047420760096248670675331203952427555728942574647160308159222099681014350348434181399125971877431422427473169756473886566275217937661952 : Int) = (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * 16288263806192114978731635141839297036627676546263132399606405059928213422753246595504305599751419709841647393234501849034077410793642190597043575241462067716277 * (4437935739280128196214784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))) = N3.frac (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875) (16258297507901264636063371047420760096248670675331203952427555728942574647160308159222099681014350348434181399125971877431422427473169756473886566275217937661952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16258297507901264636063371047420760096248670675331203952427555728942574647160308159222099681014350348434181399125971877431422427473169756473886566275217937661952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * (8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 : Int) = (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * 1 * 16258297507901264636063371047420760096248670675331203952427555728942574647160308159222099681014350348434181399125971877431422427473169756473886566275217937661952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2)))) = N3.frac (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875) (8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G032082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G032082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((504534880211 : Int) * 1099511627776 - (1009069760421 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G032082F01LogUp - q11EdgeS003G032082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1009069760421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1009069760421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1009069760421 : Int) = (1 : Int) * 1099511627776 * (1009069760421 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082F01LogUp - q11EdgeS003G032082F01LogDown) / q11EdgeS003G032082F01LogDown) = N3.frac (1) (1009069760421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29806878764485651832782846920271393509789229571440540579450518836394720186460564958573849415192975638795999231730948441957607783700811220202125371504566219046912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31131850942291107896008533080012806881827420792313979668576807729074493732866237706529702643037934553496033226169097480930364332523903960 : Int) * 8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 - (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * 362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647) * (29806878764485651832782846920271393509789229571440540579450518836394720186460564958573849415192975638795999231730948441957607783700811220202125371504566219046912 : Int) = (-2558539887532137942345337437407065646729050672747231027759710069697062209437387535658789798050876446530728925861466222360560336881636332329493954858888088406035 : Int) * 362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 * 8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) = N3.frac (-2558539887532137942345337437407065646729050672747231027759710069697062209437387535658789798050876446530728925861466222360560336881636332329493954858888088406035) (29806878764485651832782846920271393509789229571440540579450518836394720186460564958573849415192975638795999231730948441957607783700811220202125371504566219046912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29806878764485651832782846920271393509789229571440540579450518836394720186460564958573849415192975638795999231730948441957607783700811220202125371504566219046912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14213027364962411800757811985145279650587668214531202592587718408772811978559763411795544345470893687627791992059206219652942554331212625599920926811488256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2558539887532137942345337437407065646729050672747231027759710069697062209437387535658789798050876446530728925861466222360560336881636332329493954858888088406035 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 29806878764485651832782846920271393509789229571440540579450518836394720186460564958573849415192975638795999231730948441957607783700811220202125371504566219046912) * (14213027364962411800757811985145279650587668214531202592587718408772811978559763411795544345470893687627791992059206219652942554331212625599920926811488256000000000000000000000 : Int) = (38186872491860010500533776325551145929794226020970358379776163796878397662088577831040153644886404049000660850756980695403003006791467539891370946121415752758543008538720967633 : Int) * 29806878764485651832782846920271393509789229571440540579450518836394720186460564958573849415192975638795999231730948441957607783700811220202125371504566219046912 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogK : Rat) * L2.lo)) = N3.frac (38186872491860010500533776325551145929794226020970358379776163796878397662088577831040153644886404049000660850756980695403003006791467539891370946121415752758543008538720967633) (14213027364962411800757811985145279650587668214531202592587718408772811978559763411795544345470893687627791992059206219652942554331212625599920926811488256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31131850942291107896008533080012806881827420792313979668576807729074493732866237706529702643037934553496033226169097480930364332523903960 : Int) * 8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 + (27089673361518634764616944787607012107754230944134620047138789070459668822879844615169628204691175248603705162026661503507415325284803466796875 : Int) * 362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647) * (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 : Int) = (-7675619662596413231063198358811232118614366690887426712686049438129545591258803056863655290796047805860366274378543197800167446058355919825344708310987995686855 : Int) * 362684713759129756590252751041708517527451882332279843943717357827957370314016379286806638177603878173849686637765093921973133823447002647 * 8129148753950632318031685523710380048124335337665601976213777864471287323580154079611049840507175174217090699562985938715711213736584878236943283137608968830976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) = N3.frac (-7675619662596413231063198358811232118614366690887426712686049438129545591258803056863655290796047805860366274378543197800167446058355919825344708310987995686855) (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1009069760421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7675619662596413231063198358811232118614366690887426712686049438129545591258803056863655290796047805860366274378543197800167446058355919825344708310987995686855 : Int) * 1009069760421 + (1 : Int) * 89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736) * (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 : Int) = (-7675619662507796328842137607111288237335893132715263946928564943346498496273495664864744053138722788815117495205596560628737087193275429980020686871949962192839 : Int) * 89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 * 1009069760421 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogUp - q11EdgeS003G032082F01LogDown) / q11EdgeS003G032082F01LogDown)) = N3.frac (-7675619662507796328842137607111288237335893132715263946928564943346498496273495664864744053138722788815117495205596560628737087193275429980020686871949962192839) (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (42639082094887235402273435955435838951763004643593607777763155226318435935679290235386633036412681062883375976177618658958827662993637876799762780434464768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7675619662507796328842137607111288237335893132715263946928564943346498496273495664864744053138722788815117495205596560628737087193275429980020686871949962192839 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736) * (42639082094887235402273435955435838951763004643593607777763155226318435935679290235386633036412681062883375976177618658958827662993637876799762780434464768000000000000000000000 : Int) = (114560617475622287617777723081746314473974282795696150259523897360541987829458822581631146847388205243487099260721792484329171943344413829310778407244864417960616811173935918221 : Int) * 89420636293456955498348540760814180529367688714321621738351556509184160559381694875721548245578926916387997695192845325872823351102433660606376114513698657140736 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogUp - q11EdgeS003G032082F01LogDown) / q11EdgeS003G032082F01LogDown)) + ((q11EdgeS003G032082F01LogK : Rat) * L2.hi)) = N3.frac (114560617475622287617777723081746314473974282795696150259523897360541987829458822581631146847388205243487099260721792484329171943344413829310778407244864417960616811173935918221) (42639082094887235402273435955435838951763004643593607777763155226318435935679290235386633036412681062883375976177618658958827662993637876799762780434464768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14213027364962411800757811985145279650587668214531202592587718408772811978559763411795544345470893687627791992059206219652942554331212625599920926811488256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2954114507420 : Int) * 14213027364962411800757811985145279650587668214531202592587718408772811978559763411795544345470893687627791992059206219652942554331212625599920926811488256000000000000000000000 ≤ (38186872491860010500533776325551145929794226020970358379776163796878397662088577831040153644886404049000660850756980695403003006791467539891370946121415752758543008538720967633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6641751751485989360612409476227267946939820171277144557005976242293922635693731434674160554191789191322313151311559074202084768432192487521527478639126088513358247221639774208 rfl
  have hInt115 : (38186872491860010500533776325551145929794226020970358379776163796878397662088577831040153644886404049000660850756980695403003006791467539891370946121415752758543008538720967633 : Int) * 1099511627776 < ((2954114507420 : Int)+1) * 14213027364962411800757811985145279650587668214531202592587718408772811978559763411795544345470893687627791992059206219652942554331212625599920926811488256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7571275613476422440145402508918011703647848043254058035581742166478889342866031977121383791279104496305478840747647145450857785899020138078393448172362167486641752778360225791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogK : Rat) * L2.lo))) = N3.frac (2954114507420) 1099511627776 := root129_rdn_cert (2954114507420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42639082094887235402273435955435838951763004643593607777763155226318435935679290235386633036412681062883375976177618658958827662993637876799762780434464768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2954114507422 : Int)-1) * 42639082094887235402273435955435838951763004643593607777763155226318435935679290235386633036412681062883375976177618658958827662993637876799762780434464768000000000000000000000 < (114560617475622287617777723081746314473974282795696150259523897360541987829458822581631146847388205243487099260721792484329171943344413829310778407244864417960616811173935918221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23747264240169580316323447610999422417559915234727495062622842542679389153570311543563326491979982777213300006315044444726552182879876758625243116201556986844706907884928106495 rfl
  have hInt119 : (114560617475622287617777723081746314473974282795696150259523897360541987829458822581631146847388205243487099260721792484329171943344413829310778407244864417960616811173935918221 : Int) * 1099511627776 ≤ (2954114507422 : Int) * 42639082094887235402273435955435838951763004643593607777763155226318435935679290235386633036412681062883375976177618658958827662993637876799762780434464768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18891817854717655085949988344436416534203089408866112715140312683639046782108978691823306544432698285670075969862574214232275480113761118174519664232907781155293092115071893504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogUp - q11EdgeS003G032082F01LogDown) / q11EdgeS003G032082F01LogDown)) + ((q11EdgeS003G032082F01LogK : Rat) * L2.hi))) = N3.frac (2954114507422) 1099511627776 := root129_rup_cert (2954114507422 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082F01LogPositive.lo = N3.frac (738528626855) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G032082F01LogPositive.hi = N3.frac (1477057253711) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2954114507420 : Int) * 274877906944 = (738528626855 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogK : Rat) * L2.lo))) = q11EdgeS003G032082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2954114507422 : Int) * 549755813888 = (1477057253711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082F01LogY * q11EdgeS003G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F01LogY) * q11EdgeS003G032082F01LogP6) / ((1 : Rat) - (q11EdgeS003G032082F01LogY ^ 2))))) + ((q11EdgeS003G032082F01LogUp - q11EdgeS003G032082F01LogDown) / q11EdgeS003G032082F01LogDown)) + ((q11EdgeS003G032082F01LogK : Rat) * L2.hi))) = q11EdgeS003G032082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082F01LogValue : QI := ⟨((738528626855 : Rat) / 274877906944), ((1477057253711 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082F01LogValue_exact : logI q11EdgeS003G032082F01LogArgument = q11EdgeS003G032082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082F01LogArgument q11EdgeS003G032082F01LogK q11EdgeS003G032082F01LogPositive q11EdgeS003G032082F01LogValue q11EdgeS003G032082F01LogK_exact q11EdgeS003G032082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01LogArgument = N3.frac (24856171750979358326460388445623498956324761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (24856171750979358326460388445623498956324761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24856171750979358326460388445623498956324760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F01LogPositive.lo = N3.frac (738528626855) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G032082F01LogPositive.hi = N3.frac (1477057253711) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G032082F01LogValue.lo = N3.frac (738528626855) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G032082F01LogValue.hi = N3.frac (1477057253711) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (738528626855 : Int) * 274877906944 = (738528626855 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G032082F01LogPositive.lo = q11EdgeS003G032082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1477057253711 : Int) * 549755813888 = (1477057253711 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G032082F01LogPositive.hi = q11EdgeS003G032082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082F01AtanMagnitude : Rat := ((4951917236413492266181 : Rat) / 578521766825000000000)
def q11EdgeS003G032082F01AtanReduced : Rat := ((578521766825000000000 : Rat) / 4951917236413492266181)
def q11EdgeS003G032082F01AtanRatio : Rat := ((578521766825000000000 : Rat) / 4951917236413492266181)
def q11EdgeS003G032082F01AtanDown : Rat := ((128453562363 : Rat) / 1099511627776)
def q11EdgeS003G032082F01AtanUp : Rat := ((32113390591 : Rat) / 274877906944)
def q11EdgeS003G032082F01AtanIndex : Nat := 0
theorem q11EdgeS003G032082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082F01AtanArgument = q11EdgeS003G032082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082F01AtanArgument = N3.frac (4951917236413492266181) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (4951917236413492266181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4951917236413492266181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082F01AtanMagnitude = N3.frac (4951917236413492266181) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4951917236413492266181 : Int) * 578521766825000000000 = (4951917236413492266181 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082F01AtanArgument = q11EdgeS003G032082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082F01AtanMagnitude = q11EdgeS003G032082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G032082F01AtanMagnitude = N3.frac (4951917236413492266181) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (4951917236413492266181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4373395469588492266180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (4951917236413492266181 : Int) = (578521766825000000000 : Int) * 1 * (4951917236413492266181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082F01AtanMagnitude) = N3.frac (578521766825000000000) (4951917236413492266181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082F01AtanReduced = N3.frac (578521766825000000000) (4951917236413492266181) := rfl
  have hInt14 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 4951917236413492266181 = (578521766825000000000 : Int) * 4951917236413492266181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082F01AtanMagnitude) = q11EdgeS003G032082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082F01AtanIndex_exact : atIdx q11EdgeS003G032082F01AtanReduced = q11EdgeS003G032082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G032082F01AtanReduced = N3.frac (578521766825000000000) (4951917236413492266181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4951917236413492266181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4951917236413492266180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (578521766825000000000 : Int) * 8 < (1 : Int) * 4951917236413492266181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323743101813492266180 rfl
  have hBridge13 : q11EdgeS003G032082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G032082F01AtanIndex]
theorem q11EdgeS003G032082F01AtanRatio_exact : (q11EdgeS003G032082F01AtanReduced - (q11EdgeS003G032082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082F01AtanReduced * ((q11EdgeS003G032082F01AtanIndex : Rat) / 4)) = q11EdgeS003G032082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G032082F01AtanReduced = N3.frac (578521766825000000000) (4951917236413492266181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G032082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G032082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G032082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 1 - (0 : Int) * 4951917236413492266181) * (4951917236413492266181 : Int) = (578521766825000000000 : Int) * 4951917236413492266181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G032082F01AtanReduced - ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (578521766825000000000) (4951917236413492266181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4951917236413492266181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G032082F01AtanReduced * ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082F01AtanReduced * ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (578521766825000000000 : Int) * 1 * (4951917236413492266181 : Int) = (578521766825000000000 : Int) * 4951917236413492266181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F01AtanReduced - ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F01AtanReduced * ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (578521766825000000000) (4951917236413492266181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082F01AtanRatio = N3.frac (578521766825000000000) (4951917236413492266181) := rfl
  have hInt35 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4951917236413492266181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (578521766825000000000 : Int) * 4951917236413492266181 = (578521766825000000000 : Int) * 4951917236413492266181 := rfl
  have hBridge38 : ((q11EdgeS003G032082F01AtanReduced - ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F01AtanReduced * ((q11EdgeS003G032082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082F01AtanDown_exact : rdn q11EdgeS003G032082F01AtanRatio = q11EdgeS003G032082F01AtanDown := by
  have hBridge1 : q11EdgeS003G032082F01AtanRatio = N3.frac (578521766825000000000) (4951917236413492266181) := rfl
  have hInt2 : 0 < (4951917236413492266181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128453562363 : Int) * 4951917236413492266181 ≤ (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1548122062700720654297 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 < ((128453562363 : Int)+1) * 4951917236413492266181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3403795173712771611883 rfl
  have hBridge5 : (rdn q11EdgeS003G032082F01AtanRatio) = N3.frac (128453562363) 1099511627776 := root129_rdn_cert (128453562363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128453562363 : Int) * 1099511627776 = (128453562363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082F01AtanRatio) = q11EdgeS003G032082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082F01AtanUp_exact : rup q11EdgeS003G032082F01AtanRatio = q11EdgeS003G032082F01AtanUp := by
  have hBridge1 : q11EdgeS003G032082F01AtanRatio = N3.frac (578521766825000000000) (4951917236413492266181) := rfl
  have hInt2 : 0 < (4951917236413492266181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128453562364 : Int)-1) * 4951917236413492266181 < (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1548122062700720654296 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 ≤ (128453562364 : Int) * 4951917236413492266181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403795173712771611884 rfl
  have hBridge5 : (rup q11EdgeS003G032082F01AtanRatio) = N3.frac (128453562364) 1099511627776 := root129_rup_cert (128453562364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F01AtanUp = N3.frac (32113390591) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128453562364 : Int) * 274877906944 = (32113390591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082F01AtanRatio) = q11EdgeS003G032082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082F01AtanH0 : Rat := ((141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G032082F01AtanH1 : Rat := ((116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G032082F01AtanH2 : Rat := ((19247829782407151566289167031026810992222128192126099237451935646753533651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G032082F01AtanH3 : Rat := ((15907760520010172878962361108181942745459153457431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G032082F01AtanH4 : Rat := ((13149681156607214750474015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G032082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F01AtanP1 : Rat := ((16500317683745130143769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G032082F01AtanP2 : Rat := ((272260483664512256664291144865607210609525361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G032082F01AtanP3 : Rat := ((4492384473194553721543593266057819204894840029370217257362781625609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G032082F01AtanP4 : Rat := ((74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G032082F01AtanP5 : Rat := ((1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G032082F01AtanP6 : Rat := ((20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G032082F01AtanH6_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 6 0 = q11EdgeS003G032082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082F01AtanH5_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 5 1 = q11EdgeS003G032082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16500317683745130143769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH6)) = q11EdgeS003G032082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F01AtanDown ^ 2) 5 0 q11EdgeS003G032082F01AtanH6 q11EdgeS003G032082F01AtanH5 q11EdgeS003G032082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e662e7b4a5653c5f : q11EdgeS003G032082F01AtanH4 = N3.frac (13149681156607214750474015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanH4_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 4 2 = q11EdgeS003G032082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH4 = N3.frac (13149681156607214750474015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e662e7b4a5653c5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16500317683745130143769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16500317683745130143769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH5) = N3.frac (-16500317683745130143769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16500317683745130143769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13149681156607214750474015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH5)) = N3.frac (13149681156607214750474015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13149681156607214750474015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13149681156607214750474015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH5)) = q11EdgeS003G032082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F01AtanDown ^ 2) 4 1 q11EdgeS003G032082F01AtanH5 q11EdgeS003G032082F01AtanH4 q11EdgeS003G032082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b70be2e9202c8edb : q11EdgeS003G032082F01AtanH3 = N3.frac (15907760520010172878962361108181942745459153457431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanH3_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 3 3 = q11EdgeS003G032082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH3 = N3.frac (15907760520010172878962361108181942745459153457431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b70be2e9202c8edb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F01AtanH4 = N3.frac (13149681156607214750474015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e662e7b4a5653c5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16500317683745130143769 : Int) * (13149681156607214750474015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-24108212947108460182596007385310067250872073615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH4) = N3.frac (-24108212947108460182596007385310067250872073615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-24108212947108460182596007385310067250872073615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15907760520010172878962361108181942745459153457431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH4)) = N3.frac (15907760520010172878962361108181942745459153457431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15907760520010172878962361108181942745459153457431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15907760520010172878962361108181942745459153457431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH4)) = q11EdgeS003G032082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F01AtanDown ^ 2) 3 2 q11EdgeS003G032082F01AtanH4 q11EdgeS003G032082F01AtanH3 q11EdgeS003G032082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_635b187b42ef3ccf : q11EdgeS003G032082F01AtanH2 = N3.frac (19247829782407151566289167031026810992222128192126099237451935646753533651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanH2_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 2 4 = q11EdgeS003G032082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH2 = N3.frac (19247829782407151566289167031026810992222128192126099237451935646753533651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_635b187b42ef3ccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F01AtanH3 = N3.frac (15907760520010172878962361108181942745459153457431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b70be2e9202c8edb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16500317683745130143769 : Int) * (15907760520010172878962361108181942745459153457431 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-37497586031015211825421095429058536376038934701141860377146513493056777 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH3) = N3.frac (-37497586031015211825421095429058536376038934701141860377146513493056777) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-37497586031015211825421095429058536376038934701141860377146513493056777 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19247829782407151566289167031026810992222128192126099237451935646753533651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH3)) = N3.frac (19247829782407151566289167031026810992222128192126099237451935646753533651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19247829782407151566289167031026810992222128192126099237451935646753533651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19247829782407151566289167031026810992222128192126099237451935646753533651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH3)) = q11EdgeS003G032082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F01AtanDown ^ 2) 2 3 q11EdgeS003G032082F01AtanH3 q11EdgeS003G032082F01AtanH2 q11EdgeS003G032082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4316fec5646e6bd5 : q11EdgeS003G032082F01AtanH1 = N3.frac (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanH1_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 1 5 = q11EdgeS003G032082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH1 = N3.frac (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4316fec5646e6bd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F01AtanH2 = N3.frac (19247829782407151566289167031026810992222128192126099237451935646753533651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_635b187b42ef3ccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-16500317683745130143769 : Int) * (19247829782407151566289167031026810992222128192126099237451935646753533651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-317595306132368903467908570286875119625717819830759160534123057993285094922023647160478409470619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH2) = N3.frac (-317595306132368903467908570286875119625717819830759160534123057993285094922023647160478409470619) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-317595306132368903467908570286875119625717819830759160534123057993285094922023647160478409470619 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH2)) = N3.frac (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH2)) = q11EdgeS003G032082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F01AtanDown ^ 2) 1 4 q11EdgeS003G032082F01AtanH2 q11EdgeS003G032082F01AtanH1 q11EdgeS003G032082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44fb83d76a44dca7 : q11EdgeS003G032082F01AtanH0 = N3.frac (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanH0_exact : hsum (-q11EdgeS003G032082F01AtanDown ^ 2) 0 6 = q11EdgeS003G032082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge8 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (-16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F01AtanH0 = N3.frac (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44fb83d76a44dca7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F01AtanH1 = N3.frac (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4316fec5646e6bd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-16500317683745130143769 : Int) * (116526501057252947821322468128464740944271595270123624865484919256242229633169159309781479553099823 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-640908095339978806275244288271870582215017191257097481188209835520007690306277603935561289914503428526148304660532817629 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH1) = N3.frac (-640908095339978806275244288271870582215017191257097481188209835520007690306277603935561289914503428526148304660532817629) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-640908095339978806275244288271870582215017191257097481188209835520007690306277603935561289914503428526148304660532817629 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH1)) = N3.frac (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F01AtanDown ^ 2)) * q11EdgeS003G032082F01AtanH1)) = q11EdgeS003G032082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F01AtanDown ^ 2) 0 5 q11EdgeS003G032082F01AtanH1 q11EdgeS003G032082F01AtanH0 q11EdgeS003G032082F01AtanH1_exact hBridge33
theorem q11EdgeS003G032082F01AtanP0_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e643f05bed862471 : q11EdgeS003G032082F01AtanP1 = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanP1_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP1 = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e643f05bed862471
  have hBridge2 : q11EdgeS003G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge10 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16500317683745130143769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01AtanP0 * (q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16500317683745130143769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16500317683745130143769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F01AtanP0 * (q11EdgeS003G032082F01AtanDown ^ 2)) = q11EdgeS003G032082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01AtanDown ^ 2) 0 q11EdgeS003G032082F01AtanP0 q11EdgeS003G032082F01AtanP1 q11EdgeS003G032082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0d4e629a922658d : q11EdgeS003G032082F01AtanP2 = N3.frac (272260483664512256664291144865607210609525361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanP2_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP2 = N3.frac (272260483664512256664291144865607210609525361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0d4e629a922658d
  have hBridge2 : q11EdgeS003G032082F01AtanP1 = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e643f05bed862471
  have hBridge3 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge10 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16500317683745130143769 : Int) * (16500317683745130143769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (272260483664512256664291144865607210609525361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01AtanP1 * (q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (272260483664512256664291144865607210609525361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272260483664512256664291144865607210609525361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (272260483664512256664291144865607210609525361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F01AtanP1 * (q11EdgeS003G032082F01AtanDown ^ 2)) = q11EdgeS003G032082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01AtanDown ^ 2) 1 q11EdgeS003G032082F01AtanP1 q11EdgeS003G032082F01AtanP2 q11EdgeS003G032082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25f32752401ee02c : q11EdgeS003G032082F01AtanP3 = N3.frac (4492384473194553721543593266057819204894840029370217257362781625609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanP3_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP3 = N3.frac (4492384473194553721543593266057819204894840029370217257362781625609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25f32752401ee02c
  have hBridge2 : q11EdgeS003G032082F01AtanP2 = N3.frac (272260483664512256664291144865607210609525361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0d4e629a922658d
  have hBridge3 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge10 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272260483664512256664291144865607210609525361 : Int) * (16500317683745130143769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4492384473194553721543593266057819204894840029370217257362781625609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01AtanP2 * (q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (4492384473194553721543593266057819204894840029370217257362781625609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4492384473194553721543593266057819204894840029370217257362781625609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4492384473194553721543593266057819204894840029370217257362781625609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F01AtanP2 * (q11EdgeS003G032082F01AtanDown ^ 2)) = q11EdgeS003G032082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01AtanDown ^ 2) 2 q11EdgeS003G032082F01AtanP2 q11EdgeS003G032082F01AtanP3 q11EdgeS003G032082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7cc7d5163c163482 : q11EdgeS003G032082F01AtanP4 = N3.frac (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanP4_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP4 = N3.frac (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7cc7d5163c163482
  have hBridge2 : q11EdgeS003G032082F01AtanP3 = N3.frac (4492384473194553721543593266057819204894840029370217257362781625609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25f32752401ee02c
  have hBridge3 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge10 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4492384473194553721543593266057819204894840029370217257362781625609 : Int) * (16500317683745130143769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01AtanP3 * (q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F01AtanP3 * (q11EdgeS003G032082F01AtanDown ^ 2)) = q11EdgeS003G032082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01AtanDown ^ 2) 3 q11EdgeS003G032082F01AtanP3 q11EdgeS003G032082F01AtanP4 q11EdgeS003G032082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79390dce7d8ba25b : q11EdgeS003G032082F01AtanP5 = N3.frac (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanP5_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP5 = N3.frac (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79390dce7d8ba25b
  have hBridge2 : q11EdgeS003G032082F01AtanP4 = N3.frac (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7cc7d5163c163482
  have hBridge3 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge10 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74125770965234145359256291164535129569881852184083536584825753770609162690426785702180321 : Int) * (16500317683745130143769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01AtanP4 * (q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F01AtanP4 * (q11EdgeS003G032082F01AtanDown ^ 2)) = q11EdgeS003G032082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01AtanDown ^ 2) 4 q11EdgeS003G032082F01AtanP4 q11EdgeS003G032082F01AtanP5 q11EdgeS003G032082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_440caec6b2e9cdaa : q11EdgeS003G032082F01AtanP6 = N3.frac (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanP6_exact : (q11EdgeS003G032082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G032082F01AtanP6 = N3.frac (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_440caec6b2e9cdaa
  have hBridge2 : q11EdgeS003G032082F01AtanP5 = N3.frac (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79390dce7d8ba25b
  have hBridge3 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128453562363 : Int) * (128453562363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16500317683745130143769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F01AtanDown ^ 2) = (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanDown) := pow_two q11EdgeS003G032082F01AtanDown
  have hBridge10 : (q11EdgeS003G032082F01AtanDown ^ 2) = N3.frac (16500317683745130143769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1223098769478894293283041853463466145306965495344282857510047986683943477993580746180763943921150419203492569849 : Int) * (16500317683745130143769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F01AtanP5 * (q11EdgeS003G032082F01AtanDown ^ 2)) = N3.frac (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F01AtanP5 * (q11EdgeS003G032082F01AtanDown ^ 2)) = q11EdgeS003G032082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F01AtanDown ^ 2) 5 q11EdgeS003G032082F01AtanP5 q11EdgeS003G032082F01AtanP6 q11EdgeS003G032082F01AtanP5_exact hBridge19
def q11EdgeS003G032082F01AtanSeries : QI := ⟨((285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Rat) / (715 * 2 ^ 520)), ((285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G032082F01AtanShifted : QI := ⟨((285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Rat) / (715 * 2 ^ 520)), ((285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G032082F01AtanPositive : QI := ⟨((68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239 : Rat) / (13637542724609375 * 2 ^ 520)), ((68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G032082F01AtanValue : QI := ⟨((399808733497 : Rat) / 274877906944), ((799617466995 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a84f4b120991141f : q11EdgeS003G032082F01AtanSeries.lo = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9d9148bb62f10ca : q11EdgeS003G032082F01AtanSeries.hi = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanSeries_exact : atser q11EdgeS003G032082F01AtanRatio = q11EdgeS003G032082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082F01AtanRatio q11EdgeS003G032082F01AtanDown q11EdgeS003G032082F01AtanUp q11EdgeS003G032082F01AtanH0 q11EdgeS003G032082F01AtanP6 q11EdgeS003G032082F01AtanSeries
    q11EdgeS003G032082F01AtanDown_exact q11EdgeS003G032082F01AtanUp_exact q11EdgeS003G032082F01AtanH0_exact q11EdgeS003G032082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01AtanDown = N3.frac (128453562363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F01AtanUp = N3.frac (32113390591) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G032082F01AtanH0 = N3.frac (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44fb83d76a44dca7
  have hBridge7 : q11EdgeS003G032082F01AtanP6 = N3.frac (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_440caec6b2e9cdaa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128453562363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128453562363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (128453562363 : Int) * (141382835199439993624800310171893782505918801414350195724498054774215611520619988100694933140493077300448526153840579318051 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (18161128838349016763759609066087101240935999174092445469618066845811894938872140901916934517800442945582944442173797387391312140114513 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanH0) = N3.frac (18161128838349016763759609066087101240935999174092445469618066845811894938872140901916934517800442945582944442173797387391312140114513) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128453562363 : Int) * (20181518254999507964691459112697471859161246985341768050909821930628285299789897548016020727391761554882469491099540376905508644620881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) = N3.frac (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) / (13 : Rat)) = N3.frac (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((18161128838349016763759609066087101240935999174092445469618066845811894938872140901916934517800442945582944442173797387391312140114513 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanH0) - ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) / (13 : Rat))) = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((18161128838349016763759609066087101240935999174092445469618066845811894938872140901916934517800442945582944442173797387391312140114513 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2592387913748602232876809545186349346613206792504444549196225770255185505528317755481456705429118265222521141910399683245468279640043942025501803 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (285420948358506104607313624149249286355650865694775066794541385922353302740622545733841058259895312370888117581771398523177393866400694336236747638788390918909 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanH0) + ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) / (13 : Rat))) = N3.frac (285420948358506104607313624149249286355650865694775066794541385922353302740622545733841058259895312370888117581771398523177393866400694336236747638788390918909) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32113390591 : Int) * 1099511627776 - (128453562363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G032082F01AtanUp - q11EdgeS003G032082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((285420948358506104607313624149249286355650865694775066794541385922353302740622545733841058259895312370888117581771398523177393866400694336236747638788390918909 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanH0) + ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F01AtanUp - q11EdgeS003G032082F01AtanDown)) = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082F01AtanSeries.lo = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a84f4b120991141f
  have hBridge52 : q11EdgeS003G032082F01AtanSeries.hi = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d9148bb62f10ca
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanH0) - ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) / (13 : Rat))) = q11EdgeS003G032082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanH0) + ((q11EdgeS003G032082F01AtanDown * q11EdgeS003G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F01AtanUp - q11EdgeS003G032082F01AtanDown)) = q11EdgeS003G032082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce131c51a8d45645 : q11EdgeS003G032082F01AtanShifted.lo = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88753aa32c5a1a4e : q11EdgeS003G032082F01AtanShifted.hi = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanShifted_exact : atanS q11EdgeS003G032082F01AtanReduced = q11EdgeS003G032082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082F01AtanReduced q11EdgeS003G032082F01AtanRatio q11EdgeS003G032082F01AtanIndex q11EdgeS003G032082F01AtanSeries q11EdgeS003G032082F01AtanShifted
    q11EdgeS003G032082F01AtanIndex_exact q11EdgeS003G032082F01AtanRatio_exact q11EdgeS003G032082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01AtanSeries.lo = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a84f4b120991141f
  have hBridge5 : q11EdgeS003G032082F01AtanSeries.hi = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d9148bb62f10ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G032082F01AtanSeries.lo) = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G032082F01AtanSeries.hi) = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G032082F01AtanShifted.lo = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce131c51a8d45645
  have hBridge17 : q11EdgeS003G032082F01AtanShifted.hi = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88753aa32c5a1a4e
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G032082F01AtanSeries.lo) = q11EdgeS003G032082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G032082F01AtanSeries.hi) = q11EdgeS003G032082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G032082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f8fae54c0c556c3e : q11EdgeS003G032082F01AtanPositive.lo = N3.frac (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0e11e72b5845878 : q11EdgeS003G032082F01AtanPositive.hi = N3.frac (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F01AtanPositive_exact : atanP q11EdgeS003G032082F01AtanMagnitude = q11EdgeS003G032082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082F01AtanMagnitude q11EdgeS003G032082F01AtanReduced q11EdgeS003G032082F01AtanShifted q11EdgeS003G032082F01AtanPositive
    q11EdgeS003G032082F01AtanReduced_exact q11EdgeS003G032082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01AtanMagnitude = N3.frac (4951917236413492266181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (4951917236413492266181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4373395469588492266180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082F01AtanShifted.lo = N3.frac (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce131c51a8d45645
  have hBridge24 : q11EdgeS003G032082F01AtanShifted.hi = N3.frac (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88753aa32c5a1a4e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (285420948360738154820789558594687128374952979603385314466546840295217599966754686527097190678281331234578514341150674778929199601770939638847438762782388394749 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F01AtanShifted.hi) = N3.frac (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (285420948358220941936801277903632837305680367266647614047365897021941717905894475328232943306792352133290914572596921197567249901243692825476342805165585720579 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F01AtanShifted.lo) = N3.frac (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082F01AtanPositive.lo = N3.frac (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8fae54c0c556c3e
  have hBridge46 : q11EdgeS003G032082F01AtanPositive.hi = N3.frac (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0e11e72b5845878
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F01AtanShifted.hi) = q11EdgeS003G032082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F01AtanShifted.lo) = q11EdgeS003G032082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082F01AtanValue_exact : atanI q11EdgeS003G032082F01AtanArgument = q11EdgeS003G032082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082F01AtanArgument q11EdgeS003G032082F01AtanMagnitude q11EdgeS003G032082F01AtanPositive q11EdgeS003G032082F01AtanValue
    q11EdgeS003G032082F01AtanMagnitude_exact q11EdgeS003G032082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01AtanArgument = N3.frac (4951917236413492266181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (4951917236413492266181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4951917236413492266181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F01AtanPositive.lo = N3.frac (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8fae54c0c556c3e
  have hBridge10 : q11EdgeS003G032082F01AtanPositive.hi = N3.frac (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0e11e72b5845878
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1599234933988 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37260961583458672385437255345878288958932286673067290701332406256273116595732175307674576762156540387501712300604561362884812425941319231198287950912894389843059503964094464 rfl
  have hInt13 : (68084195629269868316263959771976952760517886845422642847771097053386129122766837452979343017524188488838101944539737868587695386186469916537028662668618994768173409092781239 : Int) * 1099511627776 < ((1599234933988 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9548524109456156355751357318756378917765694585348535788278660307501596692854670827156185558103889059755967282419547652546994342664841889464309993615182410156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS003G032082F01AtanPositive.lo) = N3.frac (1599234933988) 1099511627776 := root129_rdn_cert (1599234933988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1599234933990 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43241256488699620970178362023078398794013886836859674852961597262832758421747979823381475626380162483607004053159683819291567949930877225989893566005743058188546876477800447 rfl
  have hInt17 : (68084195629317880342025737773925075851925715367439085924764086762711576977384009973276553821735085730324778639910146949062241186531690841813068768701301340635043832897452873 : Int) * 1099511627776 ≤ (1599234933990 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3568229204215207771010250641556269082684094421556151636649469300941954866838866311449286693880266963650675529864425196140238818675283894672704378522333741811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS003G032082F01AtanPositive.hi) = N3.frac (1599234933990) 1099511627776 := root129_rup_cert (1599234933990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082F01AtanValue.lo = N3.frac (399808733497) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G032082F01AtanValue.hi = N3.frac (799617466995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599234933988 : Int) * 274877906944 = (399808733497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082F01AtanPositive.lo) = q11EdgeS003G032082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599234933990 : Int) * 549755813888 = (799617466995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082F01AtanPositive.hi) = q11EdgeS003G032082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082F01 : EV := ⟨⟨((537018385811 : Rat) / 274877906944), ((1074036771625 : Rat) / 549755813888)⟩, ⟨((738528626855 : Rat) / 549755813888), ((1477057253711 : Rat) / 1099511627776)⟩, ⟨((399808733497 : Rat) / 274877906944), ((799617466995 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G032082F01AtU_exact : edge q11EdgeS003G032082F01U q11EdgeS003G032082Y = q11EdgeS003G032082F01 := by
  refine q11Edge082_exact q11EdgeS003G032082F01U q11EdgeS003G032082Y q11EdgeS003G032082F01LogArgument q11EdgeS003G032082F01AtanArgument q11EdgeS003G032082F01LogValue q11EdgeS003G032082F01AtanValue q11EdgeS003G032082F01
    q11EdgeS003G032082F01LogArgument_exact q11EdgeS003G032082F01AtanArgument_exact q11EdgeS003G032082F01LogValue_exact q11EdgeS003G032082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F01U = N3.frac (4951917236413492266181) (1301057368805372845000) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (1301057368805372845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301057368805372844999 rfl
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (4951917236413492266181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4951917236413492266181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082F01LogValue.lo = N3.frac (738528626855) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G032082F01LogValue.hi = N3.frac (1477057253711) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (738528626855 : Int) * (549755813888 : Int) = (738528626855 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) = N3.frac (738528626855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1477057253711 : Int) * (1099511627776 : Int) = (1477057253711 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) = N3.frac (1477057253711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082F01AtanValue.lo = N3.frac (399808733497) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G032082F01AtanValue.hi = N3.frac (799617466995) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((738528626855 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (188772812967 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) - (1 : Rat)) = N3.frac (188772812967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4951917236413492266181 : Int) * (188772812967 : Int) * (715263852702577530670269071360000 : Int) = (934787346297547697439086892369027 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) - (1 : Rat))) = N3.frac (934787346297547697439086892369027) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (399808733497 : Int) * (1117599769847777391672295424 : Int) = (722806421546093752615703125 : Int) * 260211473761074569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.lo) = N3.frac (722806421546093752615703125) (1117599769847777391672295424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((934787346297547697439086892369027 : Int) * 1117599769847777391672295424 + (722806421546093752615703125 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (1397383456087047699113136892369027 : Int) * 715263852702577530670269071360000 * 1117599769847777391672295424 := rfl
  have hBridge57 : ((q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.lo)) = N3.frac (1397383456087047699113136892369027) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1477057253711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (377545625935 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) - (1 : Rat)) = N3.frac (377545625935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4951917236413492266181 : Int) * (377545625935 : Int) * (286105541081031012268107628544000 : Int) = (373914938520009462422917455400847 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) - (1 : Rat))) = N3.frac (373914938520009462422917455400847) (286105541081031012268107628544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (799617466995 : Int) * (2235199539695554783344590848 : Int) = (1445612843093995385752734375 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.hi) = N3.frac (1445612843093995385752734375) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (286105541081031012268107628544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((373914938520009462422917455400847 : Int) * 2235199539695554783344590848 + (1445612843093995385752734375 : Int) * 286105541081031012268107628544000) * (286105541081031012268107628544000 : Int) = (558953382436040871799267455400847 : Int) * 286105541081031012268107628544000 * 2235199539695554783344590848 := rfl
  have hBridge77 : ((q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.hi)) = N3.frac (558953382436040871799267455400847) (286105541081031012268107628544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2148073543244 : Int) * 715263852702577530670269071360000 ≤ (1397383456087047699113136892369027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342209603535649751046307763453952 rfl
  have hInt80 : (1397383456087047699113136892369027 : Int) * 1099511627776 < ((2148073543244 : Int)+1) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373054249166927779623961307906047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.lo))) = N3.frac (2148073543244) 1099511627776 := root129_rdn_cert (2148073543244 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (286105541081031012268107628544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2148073543250 : Int)-1) * 286105541081031012268107628544000 < (558953382436040871799267455400847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49730816071552205569956639670271 rfl
  have hInt84 : (558953382436040871799267455400847 : Int) * 1099511627776 ≤ (2148073543250 : Int) * 286105541081031012268107628544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236374725009478806698150988873728 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.hi))) = N3.frac (2148073543250) 1099511627776 := root129_rup_cert (2148073543250 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082F01.g.lo = N3.frac (537018385811) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2148073543244 : Int) * 274877906944 = (537018385811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.lo))) = q11EdgeS003G032082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082F01.g.hi = N3.frac (1074036771625) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2148073543250 : Int) * 549755813888 = (1074036771625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F01AtanValue.hi))) = q11EdgeS003G032082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082F01.l.lo = N3.frac (738528626855) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738528626855 : Int) * 549755813888 = (738528626855 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.lo) = q11EdgeS003G032082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082F01.l.hi = N3.frac (1477057253711) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1477057253711 : Int) * 1099511627776 = (1477057253711 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F01LogValue.hi) = q11EdgeS003G032082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082F01.a.lo = N3.frac (399808733497) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (399808733497 : Int) * 274877906944 = (399808733497 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G032082F01AtanValue.lo = q11EdgeS003G032082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082F01.a.hi = N3.frac (799617466995) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (799617466995 : Int) * 549755813888 = (799617466995 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G032082F01AtanValue.hi = q11EdgeS003G032082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082F01_exact : edge (q11EdgeS003G032082X + frequencyEdge 1) q11EdgeS003G032082Y = q11EdgeS003G032082F01 := by
  rw [q11EdgeS003G032082F01U_exact]
  exact q11EdgeS003G032082F01AtU_exact

end Li2Lean.P0.Q11Data
end
