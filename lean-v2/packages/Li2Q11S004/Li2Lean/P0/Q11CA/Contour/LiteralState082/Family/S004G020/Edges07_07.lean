/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082P07U : Rat := ((680103930692428469083 : Rat) / 719707551213591225625)
def q11EdgeS004G020082P07LogArgument : Rat := ((772951274867787638051459839676627086860889 : Rat) / 517978959273864036864935600413989656640625)
def q11EdgeS004G020082P07AtanArgument : Rat := ((680103930692428469083 : Rat) / 557144432193750000000)
theorem q11EdgeS004G020082P07U_exact : q11EdgeS004G020082X - pinnedEdge 7 = q11EdgeS004G020082P07U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (36 : Int) * 5757660409708729805000) * (719707551213591225625 : Int) = (680103930692428469083 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 7) = N3.frac (680103930692428469083) (719707551213591225625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P07U = N3.frac (680103930692428469083) (719707551213591225625) := rfl
  have hInt9 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (680103930692428469083 : Int) * 719707551213591225625 = (680103930692428469083 : Int) * 719707551213591225625 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 7) = q11EdgeS004G020082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P07LogArgument_exact : q11EdgeS004G020082P07U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P07LogArgument := by
  have hBridge1 : q11EdgeS004G020082P07U = N3.frac (680103930692428469083) (719707551213591225625) := rfl
  have hInt2 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (680103930692428469083 : Int) * (680103930692428469083 : Int) * (517978959273864036864935600413989656640625 : Int) = (462541356543291546613920777176627086860889 : Int) * 719707551213591225625 * 719707551213591225625 := rfl
  have hBridge6 : (q11EdgeS004G020082P07U * q11EdgeS004G020082P07U) = N3.frac (462541356543291546613920777176627086860889) (517978959273864036864935600413989656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07U ^ 2) = (q11EdgeS004G020082P07U * q11EdgeS004G020082P07U) := pow_two q11EdgeS004G020082P07U
  have hBridge8 : (q11EdgeS004G020082P07U ^ 2) = N3.frac (462541356543291546613920777176627086860889) (517978959273864036864935600413989656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((462541356543291546613920777176627086860889 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 517978959273864036864935600413989656640625) * (517978959273864036864935600413989656640625 : Int) = (772951274867787638051459839676627086860889 : Int) * 517978959273864036864935600413989656640625 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P07U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (772951274867787638051459839676627086860889) (517978959273864036864935600413989656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P07LogArgument = N3.frac (772951274867787638051459839676627086860889) (517978959273864036864935600413989656640625) := rfl
  have hInt23 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772951274867787638051459839676627086860889 : Int) * 517978959273864036864935600413989656640625 = (772951274867787638051459839676627086860889 : Int) * 517978959273864036864935600413989656640625 := rfl
  have hBridge26 : ((q11EdgeS004G020082P07U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P07AtanArgument_exact : q11EdgeS004G020082P07U / q11EdgeS004G020082Y = q11EdgeS004G020082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P07U = N3.frac (680103930692428469083) (719707551213591225625) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557144432193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (680103930692428469083 : Int) * 1151532081941745961 * (557144432193750000000 : Int) = (680103930692428469083 : Int) * 719707551213591225625 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P07U / q11EdgeS004G020082Y) = N3.frac (680103930692428469083) (557144432193750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P07AtanArgument = N3.frac (680103930692428469083) (557144432193750000000) := rfl
  have hInt10 : (557144432193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (557144432193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (680103930692428469083 : Int) * 557144432193750000000 = (680103930692428469083 : Int) * 557144432193750000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P07U / q11EdgeS004G020082Y) = q11EdgeS004G020082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P07LogK : Int := 1
def q11EdgeS004G020082P07LogDown : Rat := ((102546264091 : Rat) / 137438953472)
def q11EdgeS004G020082P07LogUp : Rat := ((820370112729 : Rat) / 1099511627776)
def q11EdgeS004G020082P07LogY : Rat := ((-34892689381 : Rat) / 239985217563)
theorem q11EdgeS004G020082P07LogK_exact : logRed q11EdgeS004G020082P07LogArgument = q11EdgeS004G020082P07LogK := by
  have hBridge1 : q11EdgeS004G020082P07LogArgument = N3.frac (772951274867787638051459839676627086860889) (517978959273864036864935600413989656640625) := rfl
  have hInt2 : (517978959273864036864935600413989656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-255163760093906373434704711199044558716366 : Int) * 772951274867787638051459839676627086860889 + (380766728326439480619833783753904933236239 : Int) * 517978959273864036864935600413989656640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P07LogArgument.num = (772951274867787638051459839676627086860889 : Int) ∧ q11EdgeS004G020082P07LogArgument.den = (517978959273864036864935600413989656640625 : Nat) := N3.canonical hInt2 (-255163760093906373434704711199044558716366) (380766728326439480619833783753904933236239) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 772951274867787638051459839676627086860889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (772951274867787638051459839676627086860889 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 772951274867787638051459839676627086860889 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 517978959273864036864935600413989656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (517978959273864036864935600413989656640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 517978959273864036864935600413989656640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1035957918547728073729871200827979313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772951274867787638051459839676627086860889 : Int) * 1 * (1035957918547728073729871200827979313281250 : Int) = (772951274867787638051459839676627086860889 : Int) * 517978959273864036864935600413989656640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P07LogArgument / pow2z (1 : Int)) = N3.frac (772951274867787638051459839676627086860889) (1035957918547728073729871200827979313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1035957918547728073729871200827979313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035957918547728073729871200827979313281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (772951274867787638051459839676627086860889 : Int) * 3 ≤ (4 : Int) * 1035957918547728073729871200827979313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1824977849587549380765105284282035992542333 rfl
  have hBridge42 : (q11EdgeS004G020082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1035957918547728073729871200827979313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035957918547728073729871200827979313281249 rfl
  have hInt45 : (2 : Int) * 1035957918547728073729871200827979313281250 ≤ (772951274867787638051459839676627086860889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246937987507906766694637117373922634020167 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 772951274867787638051459839676627086860889 : Int) - (Nat.log2 517978959273864036864935600413989656640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G020082P07LogDown_exact : rdn (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK) = q11EdgeS004G020082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogArgument = N3.frac (772951274867787638051459839676627086860889) (517978959273864036864935600413989656640625) := rfl
  have hInt10 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1035957918547728073729871200827979313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (772951274867787638051459839676627086860889 : Int) * 1 * (1035957918547728073729871200827979313281250 : Int) = (772951274867787638051459839676627086860889 : Int) * 517978959273864036864935600413989656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK) = N3.frac (772951274867787638051459839676627086860889) (1035957918547728073729871200827979313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1035957918547728073729871200827979313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820370112728 : Int) * 1035957918547728073729871200827979313281250 ≤ (772951274867787638051459839676627086860889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951663207786192731770121562757916391702864 rfl
  have hInt18 : (772951274867787638051459839676627086860889 : Int) * 1099511627776 < ((820370112728 : Int)+1) * 1035957918547728073729871200827979313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84294710761535341959749638070062921578385 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK)) = N3.frac (820370112728) 1099511627776 := root129_rdn_cert (820370112728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P07LogDown = N3.frac (102546264091) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820370112728 : Int) * 137438953472 = (102546264091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK)) = q11EdgeS004G020082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P07LogUp_exact : rup (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK) = q11EdgeS004G020082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogArgument = N3.frac (772951274867787638051459839676627086860889) (517978959273864036864935600413989656640625) := rfl
  have hInt10 : (517978959273864036864935600413989656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1035957918547728073729871200827979313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (772951274867787638051459839676627086860889 : Int) * 1 * (1035957918547728073729871200827979313281250 : Int) = (772951274867787638051459839676627086860889 : Int) * 517978959273864036864935600413989656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK) = N3.frac (772951274867787638051459839676627086860889) (1035957918547728073729871200827979313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1035957918547728073729871200827979313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820370112729 : Int)-1) * 1035957918547728073729871200827979313281250 < (772951274867787638051459839676627086860889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951663207786192731770121562757916391702863 rfl
  have hInt18 : (772951274867787638051459839676627086860889 : Int) * 1099511627776 ≤ (820370112729 : Int) * 1035957918547728073729871200827979313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84294710761535341959749638070062921578386 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK)) = N3.frac (820370112729) 1099511627776 := root129_rup_cert (820370112729 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P07LogUp = N3.frac (820370112729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820370112729 : Int) * 1099511627776 = (820370112729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P07LogArgument / pow2z q11EdgeS004G020082P07LogK)) = q11EdgeS004G020082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P07LogY_exact : logCoordinate q11EdgeS004G020082P07LogDown = q11EdgeS004G020082P07LogY := by
  have hBridge1 : q11EdgeS004G020082P07LogDown = N3.frac (102546264091) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102546264091 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34892689381 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P07LogDown - (1 : Rat)) = N3.frac (-34892689381) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102546264091 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239985217563 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P07LogDown + (1 : Rat)) = N3.frac (239985217563) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34892689381 : Int) * 137438953472 * (239985217563 : Int) = (-34892689381 : Int) * 137438953472 * (239985217563 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P07LogDown - (1 : Rat)) / (q11EdgeS004G020082P07LogDown + (1 : Rat))) = N3.frac (-34892689381) (239985217563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P07LogDown = ((q11EdgeS004G020082P07LogDown - (1 : Rat)) / (q11EdgeS004G020082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P07LogDown = N3.frac (-34892689381) (239985217563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt23 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34892689381 : Int) * 239985217563 = (-34892689381 : Int) * 239985217563 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P07LogDown = q11EdgeS004G020082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P07LogH0 : Rat := ((1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348 : Rat) / 1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415)
def q11EdgeS004G020082P07LogH1 : Rat := ((6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453 : Rat) / 18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535)
def q11EdgeS004G020082P07LogH2 : Rat := ((64655055299772929076947741341603311378630326911866398696532287732128 : Rat) / 318387271135836553639646402027108344858109361567659345464779893112015)
def q11EdgeS004G020082P07LogH3 : Rat := ((160591582010374524390490056074115723469747745 : Rat) / 1105647555293737440728977989511430053591380987)
def q11EdgeS004G020082P07LogH4 : Rat := ((2169964475038772497364 : Rat) / 19197634882920147886323)
def q11EdgeS004G020082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P07LogP1 : Rat := ((1217499772238950163161 : Rat) / 57592904648760443658969)
def q11EdgeS004G020082P07LogP2 : Rat := ((1482305695401895522392857779058668521511921 : Rat) / 3316942665881212322186933968534290160774142961)
def q11EdgeS004G020082P07LogP3 : Rat := ((1804706846540306434651887742976803995011477844988700161356542281 : Rat) / 191032362681501932183787841216265006914865616940595607278867935867209)
def q11EdgeS004G020082P07LogP4 : Rat := ((2197230174620897068437386237366860225636126760103103050155740007583312737139745110241 : Rat) / 11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521)
def q11EdgeS004G020082P07LogP5 : Rat := ((2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801 : Rat) / 633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849)
def q11EdgeS004G020082P07LogP6 : Rat := ((3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961 : Rat) / 36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681)
theorem q11EdgeS004G020082P07LogH6_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 6 0 = q11EdgeS004G020082P07LogH6 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P07LogH5_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 5 1 = q11EdgeS004G020082P07LogH5 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1217499772238950163161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57592904648760443658969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH6)) = q11EdgeS004G020082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 5 0 q11EdgeS004G020082P07LogH6 q11EdgeS004G020082P07LogH5 q11EdgeS004G020082P07LogH6_exact hBridge32
theorem q11EdgeS004G020082P07LogH4_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 4 2 = q11EdgeS004G020082P07LogH4 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH4 = N3.frac (2169964475038772497364) (19197634882920147886323) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1217499772238950163161 : Int) * (1 : Int) * (57592904648760443658969 : Int) = (110681797476268196651 : Int) * 57592904648760443658969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH5) = N3.frac (110681797476268196651) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19197634882920147886323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57592904648760443658969 + (110681797476268196651 : Int) * 9) * (19197634882920147886323 : Int) = (2169964475038772497364 : Int) * 9 * 57592904648760443658969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH5)) = N3.frac (2169964475038772497364) (19197634882920147886323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19197634882920147886323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19197634882920147886323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2169964475038772497364 : Int) * 19197634882920147886323 = (2169964475038772497364 : Int) * 19197634882920147886323 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH5)) = q11EdgeS004G020082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 4 1 q11EdgeS004G020082P07LogH5 q11EdgeS004G020082P07LogH4 q11EdgeS004G020082P07LogH5_exact hBridge32
theorem q11EdgeS004G020082P07LogH3_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 3 3 = q11EdgeS004G020082P07LogH3 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH3 = N3.frac (160591582010374524390490056074115723469747745) (1105647555293737440728977989511430053591380987) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P07LogH4 = N3.frac (2169964475038772497364) (19197634882920147886323) := rfl
  have hInt19 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19197634882920147886323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1105647555293737440728977989511430053591380987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1217499772238950163161 : Int) * (2169964475038772497364 : Int) * (1105647555293737440728977989511430053591380987 : Int) = (2641931254126318572064629001054287242407604 : Int) * 57592904648760443658969 * 19197634882920147886323 := rfl
  have hBridge23 : ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH4) = N3.frac (2641931254126318572064629001054287242407604) (1105647555293737440728977989511430053591380987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1105647555293737440728977989511430053591380987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1105647555293737440728977989511430053591380987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1105647555293737440728977989511430053591380987 + (2641931254126318572064629001054287242407604 : Int) * 7) * (1105647555293737440728977989511430053591380987 : Int) = (160591582010374524390490056074115723469747745 : Int) * 7 * 1105647555293737440728977989511430053591380987 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH4)) = N3.frac (160591582010374524390490056074115723469747745) (1105647555293737440728977989511430053591380987) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1105647555293737440728977989511430053591380987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1105647555293737440728977989511430053591380987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160591582010374524390490056074115723469747745 : Int) * 1105647555293737440728977989511430053591380987 = (160591582010374524390490056074115723469747745 : Int) * 1105647555293737440728977989511430053591380987 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH4)) = q11EdgeS004G020082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 3 2 q11EdgeS004G020082P07LogH4 q11EdgeS004G020082P07LogH3 q11EdgeS004G020082P07LogH4_exact hBridge32
theorem q11EdgeS004G020082P07LogH2_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 2 4 = q11EdgeS004G020082P07LogH2 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH2 = N3.frac (64655055299772929076947741341603311378630326911866398696532287732128) (318387271135836553639646402027108344858109361567659345464779893112015) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P07LogH3 = N3.frac (160591582010374524390490056074115723469747745) (1105647555293737440728977989511430053591380987) := rfl
  have hInt19 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1105647555293737440728977989511430053591380987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63677454227167310727929280405421668971621872313531869092955978622403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1217499772238950163161 : Int) * (160591582010374524390490056074115723469747745 : Int) * (63677454227167310727929280405421668971621872313531869092955978622403 : Int) = (195520214521123669803692187236328481401690919666905920715261821945 : Int) * 57592904648760443658969 * 1105647555293737440728977989511430053591380987 := rfl
  have hBridge23 : ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH3) = N3.frac (195520214521123669803692187236328481401690919666905920715261821945) (63677454227167310727929280405421668971621872313531869092955978622403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63677454227167310727929280405421668971621872313531869092955978622403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (318387271135836553639646402027108344858109361567659345464779893112015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63677454227167310727929280405421668971621872313531869092955978622403 + (195520214521123669803692187236328481401690919666905920715261821945 : Int) * 5) * (318387271135836553639646402027108344858109361567659345464779893112015 : Int) = (64655055299772929076947741341603311378630326911866398696532287732128 : Int) * 5 * 63677454227167310727929280405421668971621872313531869092955978622403 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH3)) = N3.frac (64655055299772929076947741341603311378630326911866398696532287732128) (318387271135836553639646402027108344858109361567659345464779893112015) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (318387271135836553639646402027108344858109361567659345464779893112015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (318387271135836553639646402027108344858109361567659345464779893112015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64655055299772929076947741341603311378630326911866398696532287732128 : Int) * 318387271135836553639646402027108344858109361567659345464779893112015 = (64655055299772929076947741341603311378630326911866398696532287732128 : Int) * 318387271135836553639646402027108344858109361567659345464779893112015 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH3)) = q11EdgeS004G020082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 2 3 q11EdgeS004G020082P07LogH3 q11EdgeS004G020082P07LogH2 q11EdgeS004G020082P07LogH3_exact hBridge32
theorem q11EdgeS004G020082P07LogH1_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 1 5 = q11EdgeS004G020082P07LogH1 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH1 = N3.frac (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453) (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P07LogH2 = N3.frac (64655055299772929076947741341603311378630326911866398696532287732128) (318387271135836553639646402027108344858109361567659345464779893112015) := rfl
  have hInt19 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (318387271135836553639646402027108344858109361567659345464779893112015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1217499772238950163161 : Int) * (64655055299772929076947741341603311378630326911866398696532287732128 : Int) * (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) = (78717515101570268816020264708504549635373964978744408971782402740074104953312584261736608 : Int) * 57592904648760443658969 * 318387271135836553639646402027108344858109361567659345464779893112015 := rfl
  have hBridge23 : ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH2) = N3.frac (78717515101570268816020264708504549635373964978744408971782402740074104953312584261736608) (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 + (78717515101570268816020264708504549635373964978744408971782402740074104953312584261736608 : Int) * 3) * (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) = (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453 : Int) * 3 * 18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH2)) = N3.frac (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453) (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453 : Int) * 18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 = (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453 : Int) * 18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH2)) = q11EdgeS004G020082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 1 4 q11EdgeS004G020082P07LogH2 q11EdgeS004G020082P07LogH1 q11EdgeS004G020082P07LogH2_exact hBridge32
theorem q11EdgeS004G020082P07LogH0_exact : hsum (q11EdgeS004G020082P07LogY ^ 2) 0 6 = q11EdgeS004G020082P07LogH0 := by
  have hBridge1 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt2 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge6 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge8 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P07LogH0 = N3.frac (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348) (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P07LogH1 = N3.frac (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453) (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535) := rfl
  have hInt19 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1217499772238950163161 : Int) * (6191000097736661225786948002659836669915055231249695956952190097683439676947993053187207453 : Int) * (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) = (7537541208925703241920791860527380025038610037671725450176054693675613390977681637047433017914778487972305238933 : Int) * 57592904648760443658969 * 18336847747905272870912783213853996360839043798812854643941223084830096715984041406776412535 := rfl
  have hBridge23 : ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH1) = N3.frac (7537541208925703241920791860527380025038610037671725450176054693675613390977681637047433017914778487972305238933) (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 + (7537541208925703241920791860527380025038610037671725450176054693675613390977681637047433017914778487972305238933 : Int) * 1) * (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) = (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348 : Int) * 1 * 1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH1)) = N3.frac (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348) (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348 : Int) * 1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 = (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348 : Int) * 1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P07LogY ^ 2) * q11EdgeS004G020082P07LogH1)) = q11EdgeS004G020082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 0 5 q11EdgeS004G020082P07LogH1 q11EdgeS004G020082P07LogH0 q11EdgeS004G020082P07LogH1_exact hBridge32
theorem q11EdgeS004G020082P07LogP0_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P07LogP0 := by
  have hBridge1 : q11EdgeS004G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P07LogP1_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P07LogP1 := by
  have hBridge1 : q11EdgeS004G020082P07LogP1 = N3.frac (1217499772238950163161) (57592904648760443658969) := rfl
  have hBridge2 : q11EdgeS004G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt4 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge8 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge10 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1217499772238950163161 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 1 * 57592904648760443658969 := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogP0 * (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1217499772238950163161 : Int) * 57592904648760443658969 = (1217499772238950163161 : Int) * 57592904648760443658969 := rfl
  have hBridge19 : (q11EdgeS004G020082P07LogP0 * (q11EdgeS004G020082P07LogY ^ 2)) = q11EdgeS004G020082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 0 q11EdgeS004G020082P07LogP0 q11EdgeS004G020082P07LogP1 q11EdgeS004G020082P07LogP0_exact hBridge19
theorem q11EdgeS004G020082P07LogP2_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P07LogP2 := by
  have hBridge1 : q11EdgeS004G020082P07LogP2 = N3.frac (1482305695401895522392857779058668521511921) (3316942665881212322186933968534290160774142961) := rfl
  have hBridge2 : q11EdgeS004G020082P07LogP1 = N3.frac (1217499772238950163161) (57592904648760443658969) := rfl
  have hBridge3 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt4 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge8 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge10 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge9.trans hBridge8
  have hInt11 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3316942665881212322186933968534290160774142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1217499772238950163161 : Int) * (1217499772238950163161 : Int) * (3316942665881212322186933968534290160774142961 : Int) = (1482305695401895522392857779058668521511921 : Int) * 57592904648760443658969 * 57592904648760443658969 := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogP1 * (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (1482305695401895522392857779058668521511921) (3316942665881212322186933968534290160774142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3316942665881212322186933968534290160774142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3316942665881212322186933968534290160774142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1482305695401895522392857779058668521511921 : Int) * 3316942665881212322186933968534290160774142961 = (1482305695401895522392857779058668521511921 : Int) * 3316942665881212322186933968534290160774142961 := rfl
  have hBridge19 : (q11EdgeS004G020082P07LogP1 * (q11EdgeS004G020082P07LogY ^ 2)) = q11EdgeS004G020082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 1 q11EdgeS004G020082P07LogP1 q11EdgeS004G020082P07LogP2 q11EdgeS004G020082P07LogP1_exact hBridge19
theorem q11EdgeS004G020082P07LogP3_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P07LogP3 := by
  have hBridge1 : q11EdgeS004G020082P07LogP3 = N3.frac (1804706846540306434651887742976803995011477844988700161356542281) (191032362681501932183787841216265006914865616940595607278867935867209) := rfl
  have hBridge2 : q11EdgeS004G020082P07LogP2 = N3.frac (1482305695401895522392857779058668521511921) (3316942665881212322186933968534290160774142961) := rfl
  have hBridge3 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt4 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge8 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge10 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge9.trans hBridge8
  have hInt11 : (3316942665881212322186933968534290160774142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (191032362681501932183787841216265006914865616940595607278867935867209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1482305695401895522392857779058668521511921 : Int) * (1217499772238950163161 : Int) * (191032362681501932183787841216265006914865616940595607278867935867209 : Int) = (1804706846540306434651887742976803995011477844988700161356542281 : Int) * 3316942665881212322186933968534290160774142961 * 57592904648760443658969 := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogP2 * (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (1804706846540306434651887742976803995011477844988700161356542281) (191032362681501932183787841216265006914865616940595607278867935867209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (191032362681501932183787841216265006914865616940595607278867935867209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (191032362681501932183787841216265006914865616940595607278867935867209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1804706846540306434651887742976803995011477844988700161356542281 : Int) * 191032362681501932183787841216265006914865616940595607278867935867209 = (1804706846540306434651887742976803995011477844988700161356542281 : Int) * 191032362681501932183787841216265006914865616940595607278867935867209 := rfl
  have hBridge19 : (q11EdgeS004G020082P07LogP2 * (q11EdgeS004G020082P07LogY ^ 2)) = q11EdgeS004G020082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 2 q11EdgeS004G020082P07LogP2 q11EdgeS004G020082P07LogP3 q11EdgeS004G020082P07LogP2_exact hBridge19
theorem q11EdgeS004G020082P07LogP4_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P07LogP4 := by
  have hBridge1 : q11EdgeS004G020082P07LogP4 = N3.frac (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241) (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521) := rfl
  have hBridge2 : q11EdgeS004G020082P07LogP3 = N3.frac (1804706846540306434651887742976803995011477844988700161356542281) (191032362681501932183787841216265006914865616940595607278867935867209) := rfl
  have hBridge3 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt4 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge8 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge10 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge9.trans hBridge8
  have hInt11 : (191032362681501932183787841216265006914865616940595607278867935867209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1804706846540306434651887742976803995011477844988700161356542281 : Int) * (1217499772238950163161 : Int) * (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 : Int) = (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241 : Int) * 191032362681501932183787841216265006914865616940595607278867935867209 * 57592904648760443658969 := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogP3 * (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241) (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241 : Int) * 11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 = (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241 : Int) * 11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 := rfl
  have hBridge19 : (q11EdgeS004G020082P07LogP3 * (q11EdgeS004G020082P07LogY ^ 2)) = q11EdgeS004G020082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 3 q11EdgeS004G020082P07LogP3 q11EdgeS004G020082P07LogP4 q11EdgeS004G020082P07LogP3_exact hBridge19
theorem q11EdgeS004G020082P07LogP5_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P07LogP5 := by
  have hBridge1 : q11EdgeS004G020082P07LogP5 = N3.frac (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801) (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849) := rfl
  have hBridge2 : q11EdgeS004G020082P07LogP4 = N3.frac (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241) (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521) := rfl
  have hBridge3 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt4 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge8 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge10 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge9.trans hBridge8
  have hInt11 : (11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2197230174620897068437386237366860225636126760103103050155740007583312737139745110241 : Int) * (1217499772238950163161 : Int) * (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 : Int) = (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801 : Int) * 11002108648743163722547669928312397816503426279287712786364733850898058029590424844065847521 * 57592904648760443658969 := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogP4 * (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801) (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801 : Int) * 633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 = (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801 : Int) * 633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 := rfl
  have hBridge19 : (q11EdgeS004G020082P07LogP4 * (q11EdgeS004G020082P07LogY ^ 2)) = q11EdgeS004G020082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 4 q11EdgeS004G020082P07LogP4 q11EdgeS004G020082P07LogP5 q11EdgeS004G020082P07LogP4_exact hBridge19
theorem q11EdgeS004G020082P07LogP6_exact : (q11EdgeS004G020082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P07LogP6 := by
  have hBridge1 : q11EdgeS004G020082P07LogP6 = N3.frac (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961) (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681) := rfl
  have hBridge2 : q11EdgeS004G020082P07LogP5 = N3.frac (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801) (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849) := rfl
  have hBridge3 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hInt4 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge8 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge10 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge9.trans hBridge8
  have hInt11 : (633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2675127237157490875985922016093390229799040011318660424399832802741072369745063559696963963602038882031801 : Int) * (1217499772238950163161 : Int) * (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 : Int) = (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961 : Int) * 633643394342367637071765413620172095848936400191182451596661209235016069688332873472732858051128811963639278065849 * 57592904648760443658969 := rfl
  have hBridge15 : (q11EdgeS004G020082P07LogP5 * (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961) (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961 : Int) * 36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 = (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961 : Int) * 36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 := rfl
  have hBridge19 : (q11EdgeS004G020082P07LogP5 * (q11EdgeS004G020082P07LogY ^ 2)) = q11EdgeS004G020082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07LogY ^ 2) 5 q11EdgeS004G020082P07LogP5 q11EdgeS004G020082P07LogP6 q11EdgeS004G020082P07LogP5_exact hBridge19
def q11EdgeS004G020082P07LogPositive : QI := ⟨((440114043233 : Rat) / 1099511627776), ((220057021647 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082P07LogPositive_exact : logPos q11EdgeS004G020082P07LogArgument q11EdgeS004G020082P07LogK = q11EdgeS004G020082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P07LogArgument q11EdgeS004G020082P07LogK q11EdgeS004G020082P07LogDown q11EdgeS004G020082P07LogUp q11EdgeS004G020082P07LogY q11EdgeS004G020082P07LogH0 q11EdgeS004G020082P07LogP6 q11EdgeS004G020082P07LogPositive
    q11EdgeS004G020082P07LogDown_exact q11EdgeS004G020082P07LogUp_exact q11EdgeS004G020082P07LogY_exact q11EdgeS004G020082P07LogH0_exact q11EdgeS004G020082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P07LogDown = N3.frac (102546264091) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G020082P07LogUp = N3.frac (820370112729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P07LogY = N3.frac (-34892689381) (239985217563) := rfl
  have hBridge7 : q11EdgeS004G020082P07LogH0 = N3.frac (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348) (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415) := rfl
  have hBridge8 : q11EdgeS004G020082P07LogP6 = N3.frac (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961) (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102546264091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102546264090 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239985217563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239985217562 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34892689381 : Int) * 1 < (0 : Int) * 239985217563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34892689380 rfl
  have hBridge16 : q11EdgeS004G020082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082P07LogY) = N3.frac (34892689381) (239985217563) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34892689381) (239985217563))
  have hInt18 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34892689381 : Int) * (1063609865112871765028196481227480873106599277022975811444611403418702396204865804091602196436462798427371102015348 : Int) * (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) = (-37112208645950743002014078526107687706427245074401865389013250585739264196856775742957074310874841527888275151037200858619588 : Int) * 239985217563 * 1056072323903946061786275689366953493081560666985304085994435348725026782813888122454554763418548019939398796776415 := rfl
  have hBridge22 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0) = N3.frac (-37112208645950743002014078526107687706427245074401865389013250585739264196856775742957074310874841527888275151037200858619588) (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37112208645950743002014078526107687706427245074401865389013250585739264196856775742957074310874841527888275151037200858619588 : Int) * (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) = (-74224417291901486004028157052215375412854490148803730778026501171478528393713551485914148621749683055776550302074401717239176 : Int) * 1 * 253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) = N3.frac (-74224417291901486004028157052215375412854490148803730778026501171478528393713551485914148621749683055776550302074401717239176) (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8757867801154242044148848631930273414765590204719294734912396365593348636574892796087912511420966302530090576392232479562573267942208544259621947403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34892689381 : Int) * (3256966801949457159400157916473687817971896482823470380997980869349670138916213752843253872341603640427897070383136880140682961 : Int) * (8757867801154242044148848631930273414765590204719294734912396365593348636574892796087912511420966302530090576392232479562573267942208544259621947403 : Int) = (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * 239985217563 * 36493363591676892089710502399084275945551858085381978477625738433255486310442421973470261463468431468415671868964367156563791838881449681 := rfl
  have hBridge32 : ((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) = N3.frac (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141) (8757867801154242044148848631930273414765590204719294734912396365593348636574892796087912511420966302530090576392232479562573267942208544259621947403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239985217563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34892689381 : Int) * (-34892689381 : Int) * (57592904648760443658969 : Int) = (1217499772238950163161 : Int) * 239985217563 * 239985217563 := rfl
  have hBridge37 : (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) = N3.frac (1217499772238950163161) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082P07LogY ^ 2) = (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogY) := pow_two q11EdgeS004G020082P07LogY
  have hBridge39 : (q11EdgeS004G020082P07LogY ^ 2) = N3.frac (1217499772238950163161) (57592904648760443658969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57592904648760443658969 - (1217499772238950163161 : Int) * 1) * (57592904648760443658969 : Int) = (56375404876521493495808 : Int) * 1 * 57592904648760443658969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2)) = N3.frac (56375404876521493495808) (57592904648760443658969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8757867801154242044148848631930273414765590204719294734912396365593348636574892796087912511420966302530090576392232479562573267942208544259621947403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57592904648760443658969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8572728640033053214046089764014392449758608303795050433852979680883113927012052783945716581189340312368932501470852608402582980922257970298141802496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56375404876521493495808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * 57592904648760443658969 * (8572728640033053214046089764014392449758608303795050433852979680883113927012052783945716581189340312368932501470852608402582980922257970298141802496 : Int) = (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * 8757867801154242044148848631930273414765590204719294734912396365593348636574892796087912511420966302530090576392232479562573267942208544259621947403 * (56375404876521493495808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))) = N3.frac (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141) (8572728640033053214046089764014392449758608303795050433852979680883113927012052783945716581189340312368932501470852608402582980922257970298141802496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8572728640033053214046089764014392449758608303795050433852979680883113927012052783945716581189340312368932501470852608402582980922257970298141802496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * (4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 : Int) = (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * 1 * 8572728640033053214046089764014392449758608303795050433852979680883113927012052783945716581189340312368932501470852608402582980922257970298141802496 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2)))) = N3.frac (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141) (4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G020082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G020082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((820370112729 : Int) * 137438953472 - (102546264091 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G020082P07LogUp - q11EdgeS004G020082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820370112728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102546264091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (820370112728 : Int) = (1 : Int) * 1099511627776 * (102546264091 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082P07LogUp - q11EdgeS004G020082P07LogDown) / q11EdgeS004G020082P07LogDown) = N3.frac (1) (820370112728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-74224417291901486004028157052215375412854490148803730778026501171478528393713551485914148621749683055776550302074401717239176 : Int) * 4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 - (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * 253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645) * (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) = (-6276647365400465605069757056162402207373569131752795850310642234511825154567159032993568742007822000788811346520793286844545080207154419042895747017 : Int) * 253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 * 4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) = N3.frac (-6276647365400465605069757056162402207373569131752795850310642234511825154567159032993568742007822000788811346520793286844545080207154419042895747017) (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6276647365400465605069757056162402207373569131752795850310642234511825154567159032993568742007822000788811346520793286844545080207154419042895747017 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240) * (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 : Int) = (818134245964102480642644472726522633176812855272378139421114339145094648647254883689146298151570321190159966341992226783313998527093173285020446308685962824526983 : Int) * 21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogK : Rat) * L2.lo)) = N3.frac (818134245964102480642644472726522633176812855272378139421114339145094648647254883689146298151570321190159966341992226783313998527093173285020446308685962824526983) (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-74224417291901486004028157052215375412854490148803730778026501171478528393713551485914148621749683055776550302074401717239176 : Int) * 4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 + (113644330944651353924516314461864531892057053362645753860616271262398383632014566462559962948941002948869426403918689819154278139372337141 : Int) * 253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645) * (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) = (-6276647364264022295623243516917239062754923812832225316684184695905662441943175196673423077382222371299401317032099022805358182015611637649172375607 : Int) * 253441746414351501151996411720226139779681151970051592401087428371113327136592890405197910479298240194719482319808376842176645 * 4286364320016526607023044882007196224879304151897525216926489840441556963506026391972858290594670156184466250735426304201291490461128985149070901248 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) = N3.frac (-6276647364264022295623243516917239062754923812832225316684184695905662441943175196673423077382222371299401317032099022805358182015611637649172375607) (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820370112728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6276647364264022295623243516917239062754923812832225316684184695905662441943175196673423077382222371299401317032099022805358182015611637649172375607 : Int) * 820370112728 + (1 : Int) * 21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240) * (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) = (-6276647364237897719328265157817327120832178475902351992051729234446573019070599013685549098442467878165414397992098874442375129419035818999652329527 : Int) * 21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 * 820370112728 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogUp - q11EdgeS004G020082P07LogDown) / q11EdgeS004G020082P07LogDown)) = N3.frac (-6276647364237897719328265157817327120832178475902351992051729234446573019070599013685549098442467878165414397992098874442375129419035818999652329527) (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6276647364237897719328265157817327120832178475902351992051729234446573019070599013685549098442467878165414397992098874442375129419035818999652329527 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240) * (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 : Int) = (818134246074973594015726034763528793872509293132912792072263089528923742731154617090466510361546923227900791993320100316857802890515160014093958857352501532808057 : Int) * 21431821600082633035115224410035981124396520759487626084632449202207784817530131959864291452973350780922331253677131521006457452305644925745354506240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogUp - q11EdgeS004G020082P07LogDown) / q11EdgeS004G020082P07LogDown)) + ((q11EdgeS004G020082P07LogK : Rat) * L2.hi)) = N3.frac (818134246074973594015726034763528793872509293132912792072263089528923742731154617090466510361546923227900791993320100316857802890515160014093958857352501532808057) (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (440114043233 : Int) * 2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 ≤ (818134245964102480642644472726522633176812855272378139421114339145094648647254883689146298151570321190159966341992226783313998527093173285020446308685962824526983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1192222518049963618974226267465478046873838943514573068449866464635875104154545282600842021965614854427278274784961358497799604978119961164321552797485735564279808 rfl
  have hInt115 : (818134245964102480642644472726522633176812855272378139421114339145094648647254883689146298151570321190159966341992226783313998527093173285020446308685962824526983 : Int) * 1099511627776 < ((440114043233 : Int)+1) * 2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 851675263329987193853382261628834728203649074472451819076879255484343632258469316232651349327772633072181111437604437496621157303836227585502447202514264435720191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogK : Rat) * L2.lo))) = N3.frac (440114043233) 1099511627776 := root129_rdn_cert (440114043233 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((440114043294 : Int)-1) * 2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 < (818134246074973594015726034763528793872509293132912792072263089528923742731154617090466510361546923227900791993320100316857802890515160014093958857352501532808057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462433973427265105839084618072134532225848670412396227677355281398798305431692946992363757752139401961440746178430872258353970132236322925189946163321820237791231 rfl
  have hInt119 : (818134246074973594015726034763528793872509293132912792072263089528923742731154617090466510361546923227900791993320100316857802890515160014093958857352501532808057 : Int) * 1099511627776 ≤ (440114043294 : Int) * 2043897781379950812827608529094312775077488017987024887526745720120218736413014598833493371293387487499459386222565795994420762281956188749824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1581463807952685706988523911022178242851639347574628659849390438721420430981321651841129613541248085538018640044134923736066792149719865824634053836678179762208768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogUp - q11EdgeS004G020082P07LogDown) / q11EdgeS004G020082P07LogDown)) + ((q11EdgeS004G020082P07LogK : Rat) * L2.hi))) = N3.frac (440114043294) 1099511627776 := root129_rup_cert (440114043294 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082P07LogPositive.lo = N3.frac (440114043233) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G020082P07LogPositive.hi = N3.frac (220057021647) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (440114043233 : Int) * 1099511627776 = (440114043233 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogK : Rat) * L2.lo))) = q11EdgeS004G020082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (440114043294 : Int) * 549755813888 = (220057021647 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082P07LogY * q11EdgeS004G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P07LogY) * q11EdgeS004G020082P07LogP6) / ((1 : Rat) - (q11EdgeS004G020082P07LogY ^ 2))))) + ((q11EdgeS004G020082P07LogUp - q11EdgeS004G020082P07LogDown) / q11EdgeS004G020082P07LogDown)) + ((q11EdgeS004G020082P07LogK : Rat) * L2.hi))) = q11EdgeS004G020082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082P07LogValue : QI := ⟨((440114043233 : Rat) / 1099511627776), ((220057021647 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082P07LogValue_exact : logI q11EdgeS004G020082P07LogArgument = q11EdgeS004G020082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P07LogArgument q11EdgeS004G020082P07LogK q11EdgeS004G020082P07LogPositive q11EdgeS004G020082P07LogValue q11EdgeS004G020082P07LogK_exact q11EdgeS004G020082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P07LogArgument = N3.frac (772951274867787638051459839676627086860889) (517978959273864036864935600413989656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (517978959273864036864935600413989656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517978959273864036864935600413989656640624 rfl
  have hInt7 : (0 : Int) * 517978959273864036864935600413989656640625 < (772951274867787638051459839676627086860889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772951274867787638051459839676627086860888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P07LogPositive.lo = N3.frac (440114043233) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082P07LogPositive.hi = N3.frac (220057021647) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G020082P07LogValue.lo = N3.frac (440114043233) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082P07LogValue.hi = N3.frac (220057021647) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (440114043233 : Int) * 1099511627776 = (440114043233 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082P07LogPositive.lo = q11EdgeS004G020082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (220057021647 : Int) * 549755813888 = (220057021647 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G020082P07LogPositive.hi = q11EdgeS004G020082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P07AtanMagnitude : Rat := ((680103930692428469083 : Rat) / 557144432193750000000)
def q11EdgeS004G020082P07AtanReduced : Rat := ((557144432193750000000 : Rat) / 680103930692428469083)
def q11EdgeS004G020082P07AtanRatio : Rat := ((188265936697714592751 : Rat) / 4391849019350963876332)
def q11EdgeS004G020082P07AtanDown : Rat := ((5891612667 : Rat) / 137438953472)
def q11EdgeS004G020082P07AtanUp : Rat := ((47132901337 : Rat) / 1099511627776)
def q11EdgeS004G020082P07AtanIndex : Nat := 3
theorem q11EdgeS004G020082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P07AtanArgument = q11EdgeS004G020082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P07AtanArgument = N3.frac (680103930692428469083) (557144432193750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (557144432193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557144432193749999999 rfl
  have hInt5 : (0 : Int) * 557144432193750000000 ≤ (680103930692428469083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680103930692428469083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P07AtanMagnitude = N3.frac (680103930692428469083) (557144432193750000000) := rfl
  have hInt8 : (557144432193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (557144432193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (680103930692428469083 : Int) * 557144432193750000000 = (680103930692428469083 : Int) * 557144432193750000000 := rfl
  have hBridge11 : q11EdgeS004G020082P07AtanArgument = q11EdgeS004G020082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P07AtanMagnitude = q11EdgeS004G020082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P07AtanMagnitude = N3.frac (680103930692428469083) (557144432193750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (557144432193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557144432193749999999 rfl
  have hInt5 : (1 : Int) * 557144432193750000000 < (680103930692428469083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122959498498678469082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (557144432193750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 557144432193750000000 * (680103930692428469083 : Int) = (557144432193750000000 : Int) * 1 * (680103930692428469083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P07AtanMagnitude) = N3.frac (557144432193750000000) (680103930692428469083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P07AtanReduced = N3.frac (557144432193750000000) (680103930692428469083) := rfl
  have hInt14 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (557144432193750000000 : Int) * 680103930692428469083 = (557144432193750000000 : Int) * 680103930692428469083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P07AtanMagnitude) = q11EdgeS004G020082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P07AtanIndex_exact : atIdx q11EdgeS004G020082P07AtanReduced = q11EdgeS004G020082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P07AtanReduced = N3.frac (557144432193750000000) (680103930692428469083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (680103930692428469083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680103930692428469082 rfl
  have hInt12 : (1 : Int) * 680103930692428469083 ≤ (557144432193750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3777051526857571530917 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (680103930692428469083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680103930692428469082 rfl
  have hInt24 : (3 : Int) * 680103930692428469083 ≤ (557144432193750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2416843665472714592751 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (680103930692428469083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680103930692428469082 rfl
  have hInt36 : (5 : Int) * 680103930692428469083 ≤ (557144432193750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1056635804087857654585 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G020082P07AtanIndex]
theorem q11EdgeS004G020082P07AtanRatio_exact : (q11EdgeS004G020082P07AtanReduced - (q11EdgeS004G020082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P07AtanReduced * ((q11EdgeS004G020082P07AtanIndex : Rat) / 4)) = q11EdgeS004G020082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P07AtanReduced = N3.frac (557144432193750000000) (680103930692428469083) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G020082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G020082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2720415722769713876332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((557144432193750000000 : Int) * 4 - (3 : Int) * 680103930692428469083) * (2720415722769713876332 : Int) = (188265936697714592751 : Int) * 680103930692428469083 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082P07AtanReduced - ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (188265936697714592751) (2720415722769713876332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (557144432193750000000 : Int) * (3 : Int) * (680103930692428469083 : Int) = (417858324145312500000 : Int) * 680103930692428469083 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082P07AtanReduced * ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (417858324145312500000) (680103930692428469083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 680103930692428469083 + (417858324145312500000 : Int) * 1) * (680103930692428469083 : Int) = (1097962254837740969083 : Int) * 1 * 680103930692428469083 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P07AtanReduced * ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1097962254837740969083) (680103930692428469083) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2720415722769713876332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (680103930692428469083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4391849019350963876332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1097962254837740969083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (188265936697714592751 : Int) * 680103930692428469083 * (4391849019350963876332 : Int) = (188265936697714592751 : Int) * 2720415722769713876332 * (1097962254837740969083 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P07AtanReduced - ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P07AtanReduced * ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (188265936697714592751) (4391849019350963876332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P07AtanRatio = N3.frac (188265936697714592751) (4391849019350963876332) := rfl
  have hInt35 : (4391849019350963876332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4391849019350963876332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (188265936697714592751 : Int) * 4391849019350963876332 = (188265936697714592751 : Int) * 4391849019350963876332 := rfl
  have hBridge38 : ((q11EdgeS004G020082P07AtanReduced - ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P07AtanReduced * ((q11EdgeS004G020082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P07AtanDown_exact : rdn q11EdgeS004G020082P07AtanRatio = q11EdgeS004G020082P07AtanDown := by
  have hBridge1 : q11EdgeS004G020082P07AtanRatio = N3.frac (188265936697714592751) (4391849019350963876332) := rfl
  have hInt2 : 0 < (4391849019350963876332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47132901336 : Int) * 4391849019350963876332 ≤ (188265936697714592751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1600210795064678272224 rfl
  have hInt4 : (188265936697714592751 : Int) * 1099511627776 < ((47132901336 : Int)+1) * 4391849019350963876332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2791638224286285604107 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P07AtanRatio) = N3.frac (47132901336) 1099511627776 := root129_rdn_cert (47132901336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47132901336 : Int) * 137438953472 = (5891612667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P07AtanRatio) = q11EdgeS004G020082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P07AtanUp_exact : rup q11EdgeS004G020082P07AtanRatio = q11EdgeS004G020082P07AtanUp := by
  have hBridge1 : q11EdgeS004G020082P07AtanRatio = N3.frac (188265936697714592751) (4391849019350963876332) := rfl
  have hInt2 : 0 < (4391849019350963876332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47132901337 : Int)-1) * 4391849019350963876332 < (188265936697714592751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600210795064678272223 rfl
  have hInt4 : (188265936697714592751 : Int) * 1099511627776 ≤ (47132901337 : Int) * 4391849019350963876332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2791638224286285604108 rfl
  have hBridge5 : (rup q11EdgeS004G020082P07AtanRatio) = N3.frac (47132901337) 1099511627776 := root129_rup_cert (47132901337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P07AtanUp = N3.frac (47132901337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47132901337 : Int) * 1099511627776 = (47132901337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P07AtanRatio) = q11EdgeS004G020082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P07AtanH0 : Rat := ((925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G020082P07AtanH1 : Rat := ((48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G020082P07AtanH2 : Rat := ((518298752080125062043745249757722753451206751309883715366929199163333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G020082P07AtanH3 : Rat := ((3919329932455202942266630747032397054299181335 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G020082P07AtanH4 : Rat := ((207471725347902795726623 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G020082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P07AtanP1 : Rat := ((34711099817954852889 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G020082P07AtanP2 : Rat := ((1204860450572025421371171386665631646321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G020082P07AtanP3 : Rat := ((41822031366511633631146755184942748218674086277756433071369 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G020082P07AtanP4 : Rat := ((1451688705352624113536631430625020068420013464614674090185920230396004832835041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G020082P07AtanP5 : Rat := ((50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G020082P07AtanP6 : Rat := ((1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G020082P07AtanH6_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 6 0 = q11EdgeS004G020082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P07AtanH5_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 5 1 = q11EdgeS004G020082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-34711099817954852889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH6)) = q11EdgeS004G020082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P07AtanDown ^ 2) 5 0 q11EdgeS004G020082P07AtanH6 q11EdgeS004G020082P07AtanH5 q11EdgeS004G020082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be9f07e39cdfb70a : q11EdgeS004G020082P07AtanH4 = N3.frac (207471725347902795726623) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanH4_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 4 2 = q11EdgeS004G020082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH4 = N3.frac (207471725347902795726623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be9f07e39cdfb70a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34711099817954852889 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-34711099817954852889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH5) = N3.frac (-34711099817954852889) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-34711099817954852889 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207471725347902795726623 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH5)) = N3.frac (207471725347902795726623) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207471725347902795726623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207471725347902795726623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH5)) = q11EdgeS004G020082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P07AtanDown ^ 2) 4 1 q11EdgeS004G020082P07AtanH5 q11EdgeS004G020082P07AtanH4 q11EdgeS004G020082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fbb990b71f40bb4 : q11EdgeS004G020082P07AtanH3 = N3.frac (3919329932455202942266630747032397054299181335) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanH3_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 3 3 = q11EdgeS004G020082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH3 = N3.frac (3919329932455202942266630747032397054299181335) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7fbb990b71f40bb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P07AtanH4 = N3.frac (207471725347902795726623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be9f07e39cdfb70a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34711099817954852889 : Int) * (207471725347902795726623 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-800174640883818663379381279102081536195983 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH4) = N3.frac (-800174640883818663379381279102081536195983) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-800174640883818663379381279102081536195983 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3919329932455202942266630747032397054299181335 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH4)) = N3.frac (3919329932455202942266630747032397054299181335) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3919329932455202942266630747032397054299181335 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3919329932455202942266630747032397054299181335 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH4)) = q11EdgeS004G020082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P07AtanDown ^ 2) 3 2 q11EdgeS004G020082P07AtanH4 q11EdgeS004G020082P07AtanH3 q11EdgeS004G020082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e76c9a443e95e02b : q11EdgeS004G020082P07AtanH2 = N3.frac (518298752080125062043745249757722753451206751309883715366929199163333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanH2_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 2 4 = q11EdgeS004G020082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH2 = N3.frac (518298752080125062043745249757722753451206751309883715366929199163333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e76c9a443e95e02b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P07AtanH3 = N3.frac (3919329932455202942266630747032397054299181335) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7fbb990b71f40bb4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-34711099817954852889 : Int) * (3919329932455202942266630747032397054299181335 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-136044252504950800718958133481027403261655764804460978863059626815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH3) = N3.frac (-136044252504950800718958133481027403261655764804460978863059626815) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-136044252504950800718958133481027403261655764804460978863059626815 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518298752080125062043745249757722753451206751309883715366929199163333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH3)) = N3.frac (518298752080125062043745249757722753451206751309883715366929199163333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518298752080125062043745249757722753451206751309883715366929199163333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518298752080125062043745249757722753451206751309883715366929199163333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH3)) = q11EdgeS004G020082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P07AtanDown ^ 2) 2 3 q11EdgeS004G020082P07AtanH3 q11EdgeS004G020082P07AtanH2 q11EdgeS004G020082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e76bc71361666e92 : q11EdgeS004G020082P07AtanH1 = N3.frac (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanH1_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 1 5 = q11EdgeS004G020082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH1 = N3.frac (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e76bc71361666e92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P07AtanH2 = N3.frac (518298752080125062043745249757722753451206751309883715366929199163333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e76c9a443e95e02b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-34711099817954852889 : Int) * (518298752080125062043745249757722753451206751309883715366929199163333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-17990719718974656471232561559833683957768106905015588629788843212802490690289625897919037 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH2) = N3.frac (-17990719718974656471232561559833683957768106905015588629788843212802490690289625897919037) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-17990719718974656471232561559833683957768106905015588629788843212802490690289625897919037 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH2)) = N3.frac (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH2)) = q11EdgeS004G020082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P07AtanDown ^ 2) 1 4 q11EdgeS004G020082P07AtanH2 q11EdgeS004G020082P07AtanH1 q11EdgeS004G020082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14d731df52b76c3d : q11EdgeS004G020082P07AtanH0 = N3.frac (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanH0_exact : hsum (-q11EdgeS004G020082P07AtanDown ^ 2) 0 6 = q11EdgeS004G020082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge8 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (-34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P07AtanH0 = N3.frac (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_14d731df52b76c3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P07AtanH1 = N3.frac (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e76bc71361666e92
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-34711099817954852889 : Int) * (48962206021391647481420776692671160948427653901871544265042763032951392553484420614844242249 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-566510673505265205616337414385026667495921868983194273810509139319540303674568091497512896884447583143157835787 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH1) = N3.frac (-566510673505265205616337414385026667495921868983194273810509139319540303674568091497512896884447583143157835787) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-566510673505265205616337414385026667495921868983194273810509139319540303674568091497512896884447583143157835787 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH1)) = N3.frac (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P07AtanDown ^ 2)) * q11EdgeS004G020082P07AtanH1)) = q11EdgeS004G020082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P07AtanDown ^ 2) 0 5 q11EdgeS004G020082P07AtanH1 q11EdgeS004G020082P07AtanH0 q11EdgeS004G020082P07AtanH1_exact hBridge33
theorem q11EdgeS004G020082P07AtanP0_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f8ce1712ef60265 : q11EdgeS004G020082P07AtanP1 = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanP1_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP1 = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f8ce1712ef60265
  have hBridge2 : q11EdgeS004G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge10 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34711099817954852889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07AtanP0 * (q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34711099817954852889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (34711099817954852889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P07AtanP0 * (q11EdgeS004G020082P07AtanDown ^ 2)) = q11EdgeS004G020082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07AtanDown ^ 2) 0 q11EdgeS004G020082P07AtanP0 q11EdgeS004G020082P07AtanP1 q11EdgeS004G020082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b8ca3ce2a93fd8c0 : q11EdgeS004G020082P07AtanP2 = N3.frac (1204860450572025421371171386665631646321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanP2_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP2 = N3.frac (1204860450572025421371171386665631646321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b8ca3ce2a93fd8c0
  have hBridge2 : q11EdgeS004G020082P07AtanP1 = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f8ce1712ef60265
  have hBridge3 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge10 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34711099817954852889 : Int) * (34711099817954852889 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1204860450572025421371171386665631646321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07AtanP1 * (q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (1204860450572025421371171386665631646321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1204860450572025421371171386665631646321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1204860450572025421371171386665631646321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P07AtanP1 * (q11EdgeS004G020082P07AtanDown ^ 2)) = q11EdgeS004G020082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07AtanDown ^ 2) 1 q11EdgeS004G020082P07AtanP1 q11EdgeS004G020082P07AtanP2 q11EdgeS004G020082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db74caa82509b420 : q11EdgeS004G020082P07AtanP3 = N3.frac (41822031366511633631146755184942748218674086277756433071369) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanP3_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP3 = N3.frac (41822031366511633631146755184942748218674086277756433071369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_db74caa82509b420
  have hBridge2 : q11EdgeS004G020082P07AtanP2 = N3.frac (1204860450572025421371171386665631646321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b8ca3ce2a93fd8c0
  have hBridge3 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge10 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1204860450572025421371171386665631646321 : Int) * (34711099817954852889 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (41822031366511633631146755184942748218674086277756433071369 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07AtanP2 * (q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (41822031366511633631146755184942748218674086277756433071369) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41822031366511633631146755184942748218674086277756433071369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (41822031366511633631146755184942748218674086277756433071369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P07AtanP2 * (q11EdgeS004G020082P07AtanDown ^ 2)) = q11EdgeS004G020082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07AtanDown ^ 2) 2 q11EdgeS004G020082P07AtanP2 q11EdgeS004G020082P07AtanP3 q11EdgeS004G020082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b8e15640a19b7e4 : q11EdgeS004G020082P07AtanP4 = N3.frac (1451688705352624113536631430625020068420013464614674090185920230396004832835041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanP4_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP4 = N3.frac (1451688705352624113536631430625020068420013464614674090185920230396004832835041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9b8e15640a19b7e4
  have hBridge2 : q11EdgeS004G020082P07AtanP3 = N3.frac (41822031366511633631146755184942748218674086277756433071369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_db74caa82509b420
  have hBridge3 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge10 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41822031366511633631146755184942748218674086277756433071369 : Int) * (34711099817954852889 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1451688705352624113536631430625020068420013464614674090185920230396004832835041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07AtanP3 * (q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (1451688705352624113536631430625020068420013464614674090185920230396004832835041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1451688705352624113536631430625020068420013464614674090185920230396004832835041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1451688705352624113536631430625020068420013464614674090185920230396004832835041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P07AtanP3 * (q11EdgeS004G020082P07AtanDown ^ 2)) = q11EdgeS004G020082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07AtanDown ^ 2) 3 q11EdgeS004G020082P07AtanP3 q11EdgeS004G020082P07AtanP4 q11EdgeS004G020082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19a4255b1d7e4f7a : q11EdgeS004G020082P07AtanP5 = N3.frac (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanP5_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP5 = N3.frac (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_19a4255b1d7e4f7a
  have hBridge2 : q11EdgeS004G020082P07AtanP4 = N3.frac (1451688705352624113536631430625020068420013464614674090185920230396004832835041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9b8e15640a19b7e4
  have hBridge3 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge10 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1451688705352624113536631430625020068420013464614674090185920230396004832835041 : Int) * (34711099817954852889 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07AtanP4 * (q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P07AtanP4 * (q11EdgeS004G020082P07AtanDown ^ 2)) = q11EdgeS004G020082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07AtanDown ^ 2) 4 q11EdgeS004G020082P07AtanP4 q11EdgeS004G020082P07AtanP5 q11EdgeS004G020082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_426c18a5a62d4442 : q11EdgeS004G020082P07AtanP6 = N3.frac (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanP6_exact : (q11EdgeS004G020082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P07AtanP6 = N3.frac (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_426c18a5a62d4442
  have hBridge2 : q11EdgeS004G020082P07AtanP5 = N3.frac (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_19a4255b1d7e4f7a
  have hBridge3 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5891612667 : Int) * (5891612667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34711099817954852889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P07AtanDown ^ 2) = (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanDown) := pow_two q11EdgeS004G020082P07AtanDown
  have hBridge10 : (q11EdgeS004G020082P07AtanDown ^ 2) = N3.frac (34711099817954852889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50389711556092586942085777372906098821415760338737777309473358032082833669668678074977997959283449 : Int) * (34711099817954852889 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P07AtanP5 * (q11EdgeS004G020082P07AtanDown ^ 2)) = N3.frac (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P07AtanP5 * (q11EdgeS004G020082P07AtanDown ^ 2)) = q11EdgeS004G020082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P07AtanDown ^ 2) 5 q11EdgeS004G020082P07AtanP5 q11EdgeS004G020082P07AtanP6 q11EdgeS004G020082P07AtanP5_exact hBridge19
def q11EdgeS004G020082P07AtanSeries : QI := ⟨((1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997 : Rat) / (5005 * 2 ^ 481)), ((1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G020082P07AtanShifted : QI := ⟨((2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877 : Rat) / (477313995361328125 * 2 ^ 481)), ((2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G020082P07AtanPositive : QI := ⟨((2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877 : Rat) / (477313995361328125 * 2 ^ 481)), ((2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G020082P07AtanValue : QI := ⟨((121558476471 : Rat) / 137438953472), ((486233905885 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ee218d332f2b005d : q11EdgeS004G020082P07AtanSeries.lo = N3.frac (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e14b0e8a98a512a0 : q11EdgeS004G020082P07AtanSeries.hi = N3.frac (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanSeries_exact : atser q11EdgeS004G020082P07AtanRatio = q11EdgeS004G020082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P07AtanRatio q11EdgeS004G020082P07AtanDown q11EdgeS004G020082P07AtanUp q11EdgeS004G020082P07AtanH0 q11EdgeS004G020082P07AtanP6 q11EdgeS004G020082P07AtanSeries
    q11EdgeS004G020082P07AtanDown_exact q11EdgeS004G020082P07AtanUp_exact q11EdgeS004G020082P07AtanH0_exact q11EdgeS004G020082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P07AtanDown = N3.frac (5891612667) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G020082P07AtanUp = N3.frac (47132901337) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P07AtanH0 = N3.frac (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_14d731df52b76c3d
  have hBridge7 : q11EdgeS004G020082P07AtanP6 = N3.frac (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_426c18a5a62d4442
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5891612667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5891612667 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5891612667 : Int) * (925322917159250746557532493063843203005093166212632831553831883477538545757508664659631180226326765900166887102453 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (5451644219800833354647565080399028254526659363573484005802633217084734106165697159070938304969586700858566889466771021572151 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanH0) = N3.frac (5451644219800833354647565080399028254526659363573484005802633217084734106165697159070938304969586700858566889466771021572151) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5891612667 : Int) * (1749082307621482941495701908760117907768558733160225053807422815631195210905543538395790306176213799997886738647534161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) = N3.frac (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) / (13 : Rat)) = N3.frac (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5451644219800833354647565080399028254526659363573484005802633217084734106165697159070938304969586700858566889466771021572151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanH0) - ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) / (13 : Rat))) = N3.frac (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5451644219800833354647565080399028254526659363573484005802633217084734106165697159070938304969586700858566889466771021572151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (10304915479208319539440497291707188929822778336620254867582568839197555304920836851332639027343589558167754082647130711262817387 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1338722420886109611480676496639474392874773204976399199057293803941362976594623529397920277970215686417016213151616950318386297845773088914608458987 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanH0) + ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) / (13 : Rat))) = N3.frac (1338722420886109611480676496639474392874773204976399199057293803941362976594623529397920277970215686417016213151616950318386297845773088914608458987) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47132901337 : Int) * 137438953472 - (5891612667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G020082P07AtanUp - q11EdgeS004G020082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1338722420886109611480676496639474392874773204976399199057293803941362976594623529397920277970215686417016213151616950318386297845773088914608458987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanH0) + ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P07AtanUp - q11EdgeS004G020082P07AtanDown)) = N3.frac (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082P07AtanSeries.lo = N3.frac (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ee218d332f2b005d
  have hBridge52 : q11EdgeS004G020082P07AtanSeries.hi = N3.frac (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e14b0e8a98a512a0
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanH0) - ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) / (13 : Rat))) = q11EdgeS004G020082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanH0) + ((q11EdgeS004G020082P07AtanDown * q11EdgeS004G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P07AtanUp - q11EdgeS004G020082P07AtanDown)) = q11EdgeS004G020082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7326f8b541c0270 : q11EdgeS004G020082P07AtanShifted.lo = N3.frac (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c38e2c2ad54c88f5 : q11EdgeS004G020082P07AtanShifted.hi = N3.frac (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanShifted_exact : atanS q11EdgeS004G020082P07AtanReduced = q11EdgeS004G020082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P07AtanReduced q11EdgeS004G020082P07AtanRatio q11EdgeS004G020082P07AtanIndex q11EdgeS004G020082P07AtanSeries q11EdgeS004G020082P07AtanShifted
    q11EdgeS004G020082P07AtanIndex_exact q11EdgeS004G020082P07AtanRatio_exact q11EdgeS004G020082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P07AtanSeries.lo = N3.frac (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ee218d332f2b005d
  have hBridge9 : q11EdgeS004G020082P07AtanSeries.hi = N3.frac (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e14b0e8a98a512a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1338722420886109603545891577649068347505590290361863723093754484743766728556045523215802693181171310890884162097052990529215654207482441242239070997 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G020082P07AtanSeries.lo) = N3.frac (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1338722420914530141286141437945719437081644007276711503824794014032838433211022745312041813956524953673441108820613953604631315193877312986102336747 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G020082P07AtanSeries.hi) = N3.frac (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P07AtanShifted.lo = N3.frac (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f7326f8b541c0270
  have hBridge21 : q11EdgeS004G020082P07AtanShifted.hi = N3.frac (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c38e2c2ad54c88f5
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G020082P07AtanSeries.lo) = q11EdgeS004G020082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G020082P07AtanSeries.hi) = q11EdgeS004G020082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_61da4102c5fe876c : q11EdgeS004G020082P07AtanPositive.lo = N3.frac (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a7a02d5ff0fad33 : q11EdgeS004G020082P07AtanPositive.hi = N3.frac (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P07AtanPositive_exact : atanP q11EdgeS004G020082P07AtanMagnitude = q11EdgeS004G020082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P07AtanMagnitude q11EdgeS004G020082P07AtanReduced q11EdgeS004G020082P07AtanShifted q11EdgeS004G020082P07AtanPositive
    q11EdgeS004G020082P07AtanReduced_exact q11EdgeS004G020082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P07AtanMagnitude = N3.frac (680103930692428469083) (557144432193750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (557144432193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557144432193749999999 rfl
  have hInt7 : (1 : Int) * 557144432193750000000 < (680103930692428469083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122959498498678469082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P07AtanShifted.lo = N3.frac (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f7326f8b541c0270
  have hBridge24 : q11EdgeS004G020082P07AtanShifted.hi = N3.frac (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c38e2c2ad54c88f5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (2045373672721027678268570372972111529733049560017134550789904744674925982486369381377000980969432522353196494758363351236902667356778832324383445557879354507684603 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P07AtanShifted.hi) = N3.frac (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (2045373672718317284575457182961533930034774613309878483947674615747967129158134004707871695931348540205983397108290631881631754369363504104106927691120085199983877 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P07AtanShifted.lo) = N3.frac (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P07AtanPositive.lo = N3.frac (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61da4102c5fe876c
  have hBridge46 : q11EdgeS004G020082P07AtanPositive.hi = N3.frac (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a7a02d5ff0fad33
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P07AtanShifted.hi) = q11EdgeS004G020082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P07AtanShifted.lo) = q11EdgeS004G020082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P07AtanValue_exact : atanI q11EdgeS004G020082P07AtanArgument = q11EdgeS004G020082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P07AtanArgument q11EdgeS004G020082P07AtanMagnitude q11EdgeS004G020082P07AtanPositive q11EdgeS004G020082P07AtanValue
    q11EdgeS004G020082P07AtanMagnitude_exact q11EdgeS004G020082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P07AtanArgument = N3.frac (680103930692428469083) (557144432193750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (557144432193750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557144432193749999999 rfl
  have hInt7 : (0 : Int) * 557144432193750000000 ≤ (680103930692428469083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680103930692428469083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P07AtanPositive.lo = N3.frac (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61da4102c5fe876c
  have hBridge10 : q11EdgeS004G020082P07AtanPositive.hi = N3.frac (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a7a02d5ff0fad33
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (972467811768 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1858097827345732133134784403710439321421763522922111158136870948274455228447298957652679176475467558949930792164416003304198126196064528400569645628187884023447552 rfl
  have hInt13 : (2635769884989303054969575165457680857180239493628967382014565397962604088063852507928774330661339540469608982317852610609721620155456226441267959573537280126063877 : Int) * 1099511627776 < ((972467811768 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1122010718783788496378935943715936517863464005466518871551025891425287194189291414185343445791831581151489379623349527776375359803011908206406354371812115976552447 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P07AtanPositive.lo) = N3.frac (972467811768) 1099511627776 := root129_rdn_cert (972467811768 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((972467811770 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1858098679028219245687413417913291028053439155529683803365386412241100326274691397634854064273331890118357030001581110540749330047663709315381316306479020725239807 rfl
  have hInt17 : (2635769884992013448677588898198906060026083042073355328053221664531506091540527368796402327812606474476012193079261825665499634001810382316947344870291931616799483 : Int) * 1099511627776 ≤ (972467811770 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1122009867101301383826306929513084811231788372858946226322510427458642096361898974203168557993967249983063141786184420539824155951412727291594683693520979274760192 rfl
  have hBridge18 : (rup q11EdgeS004G020082P07AtanPositive.hi) = N3.frac (972467811770) 1099511627776 := root129_rup_cert (972467811770 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P07AtanValue.lo = N3.frac (121558476471) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G020082P07AtanValue.hi = N3.frac (486233905885) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (972467811768 : Int) * 137438953472 = (121558476471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P07AtanPositive.lo) = q11EdgeS004G020082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (972467811770 : Int) * 549755813888 = (486233905885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P07AtanPositive.hi) = q11EdgeS004G020082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P07 : EV := ⟨⟨((-78247765507 : Rat) / 1099511627776), ((-78247765475 : Rat) / 1099511627776)⟩, ⟨((440114043233 : Rat) / 2199023255552), ((220057021647 : Rat) / 1099511627776)⟩, ⟨((121558476471 : Rat) / 137438953472), ((486233905885 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G020082P07AtU_exact : edge q11EdgeS004G020082P07U q11EdgeS004G020082Y = q11EdgeS004G020082P07 := by
  refine q11Edge082_exact q11EdgeS004G020082P07U q11EdgeS004G020082Y q11EdgeS004G020082P07LogArgument q11EdgeS004G020082P07AtanArgument q11EdgeS004G020082P07LogValue q11EdgeS004G020082P07AtanValue q11EdgeS004G020082P07
    q11EdgeS004G020082P07LogArgument_exact q11EdgeS004G020082P07AtanArgument_exact q11EdgeS004G020082P07LogValue_exact q11EdgeS004G020082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P07U = N3.frac (680103930692428469083) (719707551213591225625) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (719707551213591225625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719707551213591225624 rfl
  have hInt18 : (0 : Int) * 719707551213591225625 ≤ (680103930692428469083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680103930692428469083 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P07LogValue.lo = N3.frac (440114043233) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082P07LogValue.hi = N3.frac (220057021647) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (440114043233 : Int) * (2199023255552 : Int) = (440114043233 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) = N3.frac (440114043233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (220057021647 : Int) * (1099511627776 : Int) = (220057021647 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) = N3.frac (220057021647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P07AtanValue.lo = N3.frac (121558476471) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G020082P07AtanValue.hi = N3.frac (486233905885) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((440114043233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1758909212319 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1758909212319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1582653642315069145483229265920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (680103930692428469083 : Int) * (-1758909212319 : Int) * (1582653642315069145483229265920000 : Int) = (-1196241069029275126812030574233477 : Int) * 719707551213591225625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1196241069029275126812030574233477) (1582653642315069145483229265920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1236448158058647769908772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (121558476471 : Int) * (1236448158058647769908772864 : Int) = (846570354397157678603203125 : Int) * 1151532081941745961 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.lo) = N3.frac (846570354397157678603203125) (1236448158058647769908772864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1582653642315069145483229265920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1236448158058647769908772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1582653642315069145483229265920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1196241069029275126812030574233477 : Int) * 1236448158058647769908772864 + (846570354397157678603203125 : Int) * 1582653642315069145483229265920000) * (1582653642315069145483229265920000 : Int) = (-112631015400913298199930574233477 : Int) * 1582653642315069145483229265920000 * 1236448158058647769908772864 := rfl
  have hBridge57 : ((q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.lo)) = N3.frac (-112631015400913298199930574233477) (1582653642315069145483229265920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((220057021647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-879454606129 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) - (1 : Rat)) = N3.frac (-879454606129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (719707551213591225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (791326821157534572741614632960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (680103930692428469083 : Int) * (-879454606129 : Int) * (791326821157534572741614632960000 : Int) = (-598120534493894393519896218809707 : Int) * 719707551213591225625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) - (1 : Rat))) = N3.frac (-598120534493894393519896218809707) (791326821157534572741614632960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (486233905885 : Int) * (4945792632234591079635091456 : Int) = (3386281417595595019815234375 : Int) * 1151532081941745961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.hi) = N3.frac (3386281417595595019815234375) (4945792632234591079635091456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (791326821157534572741614632960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791326821157534572741614632960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-598120534493894393519896218809707 : Int) * 4945792632234591079635091456 + (3386281417595595019815234375 : Int) * 791326821157534572741614632960000) * (791326821157534572741614632960000 : Int) = (-56315507678599190349458718809707 : Int) * 791326821157534572741614632960000 * 4945792632234591079635091456 := rfl
  have hBridge77 : ((q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.hi)) = N3.frac (-56315507678599190349458718809707) (791326821157534572741614632960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1582653642315069145483229265920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-78247765507 : Int) * 1582653642315069145483229265920000 ≤ (-112631015400913298199930574233477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1147077367412035435187206879182848 rfl
  have hInt80 : (-112631015400913298199930574233477 : Int) * 1099511627776 < ((-78247765507 : Int)+1) * 1582653642315069145483229265920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435576274903033710296022386737151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.lo))) = N3.frac (-78247765507) 1099511627776 := root129_rdn_cert (-78247765507 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (791326821157534572741614632960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-78247765475 : Int)-1) * 791326821157534572741614632960000 < (-56315507678599190349458718809707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74937277638697946447486929338367 rfl
  have hInt84 : (-56315507678599190349458718809707 : Int) * 1099511627776 ≤ (-78247765475 : Int) * 791326821157534572741614632960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716389543518836626294127703621632 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.hi))) = N3.frac (-78247765475) 1099511627776 := root129_rup_cert (-78247765475 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P07.g.lo = N3.frac (-78247765507) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-78247765507 : Int) * 1099511627776 = (-78247765507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.lo))) = q11EdgeS004G020082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P07.g.hi = N3.frac (-78247765475) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-78247765475 : Int) * 1099511627776 = (-78247765475 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P07AtanValue.hi))) = q11EdgeS004G020082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P07.l.lo = N3.frac (440114043233) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (440114043233 : Int) * 2199023255552 = (440114043233 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.lo) = q11EdgeS004G020082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P07.l.hi = N3.frac (220057021647) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (220057021647 : Int) * 1099511627776 = (220057021647 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P07LogValue.hi) = q11EdgeS004G020082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P07.a.lo = N3.frac (121558476471) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (121558476471 : Int) * 137438953472 = (121558476471 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G020082P07AtanValue.lo = q11EdgeS004G020082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P07.a.hi = N3.frac (486233905885) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (486233905885 : Int) * 549755813888 = (486233905885 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G020082P07AtanValue.hi = q11EdgeS004G020082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P07_exact : edge (q11EdgeS004G020082X - pinnedEdge 7) q11EdgeS004G020082Y = q11EdgeS004G020082P07 := by
  rw [q11EdgeS004G020082P07U_exact]
  exact q11EdgeS004G020082P07AtU_exact

end Li2Lean.P0.Q11Data
end
