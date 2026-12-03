/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082P07U : Rat := ((31586055988636899083 : Rat) / 25352057725347475625)
def q11EdgeS003G014082P07LogArgument : Rat := ((1043834580854672339459655858449926240889 : Rat) / 642726830909350619831181645559969140625)
def q11EdgeS003G014082P07AtanArgument : Rat := ((31586055988636899083 : Rat) / 6793794811250000000)
theorem q11EdgeS003G014082P07U_exact : q11EdgeS003G014082X - pinnedEdge 7 = q11EdgeS003G014082P07U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (36 : Int) * 202816461802779805000) * (25352057725347475625 : Int) = (31586055988636899083 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 7) = N3.frac (31586055988636899083) (25352057725347475625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P07U = N3.frac (31586055988636899083) (25352057725347475625) := rfl
  have hInt9 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31586055988636899083 : Int) * 25352057725347475625 = (31586055988636899083 : Int) * 25352057725347475625 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 7) = q11EdgeS003G014082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P07LogArgument_exact : q11EdgeS003G014082P07U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P07LogArgument := by
  have hBridge1 : q11EdgeS003G014082P07U = N3.frac (31586055988636899083) (25352057725347475625) := rfl
  have hInt2 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31586055988636899083 : Int) * (31586055988636899083 : Int) * (642726830909350619831181645559969140625 : Int) = (997678932917304916333093358449926240889 : Int) * 25352057725347475625 * 25352057725347475625 := rfl
  have hBridge6 : (q11EdgeS003G014082P07U * q11EdgeS003G014082P07U) = N3.frac (997678932917304916333093358449926240889) (642726830909350619831181645559969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07U ^ 2) = (q11EdgeS003G014082P07U * q11EdgeS003G014082P07U) := pow_two q11EdgeS003G014082P07U
  have hBridge8 : (q11EdgeS003G014082P07U ^ 2) = N3.frac (997678932917304916333093358449926240889) (642726830909350619831181645559969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((997678932917304916333093358449926240889 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 642726830909350619831181645559969140625) * (642726830909350619831181645559969140625 : Int) = (1043834580854672339459655858449926240889 : Int) * 642726830909350619831181645559969140625 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P07U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (1043834580854672339459655858449926240889) (642726830909350619831181645559969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P07LogArgument = N3.frac (1043834580854672339459655858449926240889) (642726830909350619831181645559969140625) := rfl
  have hInt23 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1043834580854672339459655858449926240889 : Int) * 642726830909350619831181645559969140625 = (1043834580854672339459655858449926240889 : Int) * 642726830909350619831181645559969140625 := rfl
  have hBridge26 : ((q11EdgeS003G014082P07U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P07AtanArgument_exact : q11EdgeS003G014082P07U / q11EdgeS003G014082Y = q11EdgeS003G014082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P07U = N3.frac (31586055988636899083) (25352057725347475625) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6793794811250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31586055988636899083 : Int) * 40563292360555961 * (6793794811250000000 : Int) = (31586055988636899083 : Int) * 25352057725347475625 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P07U / q11EdgeS003G014082Y) = N3.frac (31586055988636899083) (6793794811250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P07AtanArgument = N3.frac (31586055988636899083) (6793794811250000000) := rfl
  have hInt10 : (6793794811250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6793794811250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31586055988636899083 : Int) * 6793794811250000000 = (31586055988636899083 : Int) * 6793794811250000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P07U / q11EdgeS003G014082Y) = q11EdgeS003G014082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P07LogK : Int := 1
def q11EdgeS003G014082P07LogDown : Rat := ((892842965261 : Rat) / 1099511627776)
def q11EdgeS003G014082P07LogUp : Rat := ((446421482631 : Rat) / 549755813888)
def q11EdgeS003G014082P07LogY : Rat := ((-206668662515 : Rat) / 1992354593037)
theorem q11EdgeS003G014082P07LogK_exact : logRed q11EdgeS003G014082P07LogArgument = q11EdgeS003G014082P07LogK := by
  have hBridge1 : q11EdgeS003G014082P07LogArgument = N3.frac (1043834580854672339459655858449926240889) (642726830909350619831181645559969140625) := rfl
  have hInt2 : (642726830909350619831181645559969140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (313445018047181689937820884691844784884 : Int) * 1043834580854672339459655858449926240889 + (-509057243761480419639925674056837637283 : Int) * 642726830909350619831181645559969140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P07LogArgument.num = (1043834580854672339459655858449926240889 : Int) ∧ q11EdgeS003G014082P07LogArgument.den = (642726830909350619831181645559969140625 : Nat) := N3.canonical hInt2 (313445018047181689937820884691844784884) (-509057243761480419639925674056837637283) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1043834580854672339459655858449926240889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1043834580854672339459655858449926240889 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1043834580854672339459655858449926240889 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 642726830909350619831181645559969140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (642726830909350619831181645559969140625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 642726830909350619831181645559969140625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1285453661818701239662363291119938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1043834580854672339459655858449926240889 : Int) * 1 * (1285453661818701239662363291119938281250 : Int) = (1043834580854672339459655858449926240889 : Int) * 642726830909350619831181645559969140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P07LogArgument / pow2z (1 : Int)) = N3.frac (1043834580854672339459655858449926240889) (1285453661818701239662363291119938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1285453661818701239662363291119938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285453661818701239662363291119938281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1043834580854672339459655858449926240889 : Int) * 3 ≤ (4 : Int) * 1285453661818701239662363291119938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010310904710787940270485589129974402333 rfl
  have hBridge42 : (q11EdgeS003G014082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1285453661818701239662363291119938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285453661818701239662363291119938281249 rfl
  have hInt45 : (2 : Int) * 1285453661818701239662363291119938281250 ≤ (1043834580854672339459655858449926240889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560596418926614539054240993109902160167 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1043834580854672339459655858449926240889 : Int) - (Nat.log2 642726830909350619831181645559969140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G014082P07LogDown_exact : rdn (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK) = q11EdgeS003G014082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogArgument = N3.frac (1043834580854672339459655858449926240889) (642726830909350619831181645559969140625) := rfl
  have hInt10 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1285453661818701239662363291119938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1043834580854672339459655858449926240889 : Int) * 1 * (1285453661818701239662363291119938281250 : Int) = (1043834580854672339459655858449926240889 : Int) * 642726830909350619831181645559969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK) = N3.frac (1043834580854672339459655858449926240889) (1285453661818701239662363291119938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1285453661818701239662363291119938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (892842965261 : Int) * 1285453661818701239662363291119938281250 ≤ (1043834580854672339459655858449926240889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579556250407185902492360676443281676614 rfl
  have hInt18 : (1043834580854672339459655858449926240889 : Int) * 1099511627776 < ((892842965261 : Int)+1) * 1285453661818701239662363291119938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705897411411515337170002614676656604635 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK)) = N3.frac (892842965261) 1099511627776 := root129_rdn_cert (892842965261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P07LogDown = N3.frac (892842965261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (892842965261 : Int) * 1099511627776 = (892842965261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK)) = q11EdgeS003G014082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P07LogUp_exact : rup (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK) = q11EdgeS003G014082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogArgument = N3.frac (1043834580854672339459655858449926240889) (642726830909350619831181645559969140625) := rfl
  have hInt10 : (642726830909350619831181645559969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1285453661818701239662363291119938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1043834580854672339459655858449926240889 : Int) * 1 * (1285453661818701239662363291119938281250 : Int) = (1043834580854672339459655858449926240889 : Int) * 642726830909350619831181645559969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK) = N3.frac (1043834580854672339459655858449926240889) (1285453661818701239662363291119938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1285453661818701239662363291119938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((892842965262 : Int)-1) * 1285453661818701239662363291119938281250 < (1043834580854672339459655858449926240889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579556250407185902492360676443281676613 rfl
  have hInt18 : (1043834580854672339459655858449926240889 : Int) * 1099511627776 ≤ (892842965262 : Int) * 1285453661818701239662363291119938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705897411411515337170002614676656604636 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK)) = N3.frac (892842965262) 1099511627776 := root129_rup_cert (892842965262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P07LogUp = N3.frac (446421482631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (892842965262 : Int) * 549755813888 = (446421482631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P07LogArgument / pow2z q11EdgeS003G014082P07LogK)) = q11EdgeS003G014082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P07LogY_exact : logCoordinate q11EdgeS003G014082P07LogDown = q11EdgeS003G014082P07LogY := by
  have hBridge1 : q11EdgeS003G014082P07LogDown = N3.frac (892842965261) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((892842965261 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-206668662515 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P07LogDown - (1 : Rat)) = N3.frac (-206668662515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((892842965261 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1992354593037 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P07LogDown + (1 : Rat)) = N3.frac (1992354593037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-206668662515 : Int) * 1099511627776 * (1992354593037 : Int) = (-206668662515 : Int) * 1099511627776 * (1992354593037 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P07LogDown - (1 : Rat)) / (q11EdgeS003G014082P07LogDown + (1 : Rat))) = N3.frac (-206668662515) (1992354593037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P07LogDown = ((q11EdgeS003G014082P07LogDown - (1 : Rat)) / (q11EdgeS003G014082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P07LogDown = N3.frac (-206668662515) (1992354593037) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt23 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-206668662515 : Int) * 1992354593037 = (-206668662515 : Int) * 1992354593037 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P07LogDown = q11EdgeS003G014082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P07LogH0 : Rat := ((1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796 : Rat) / 1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371)
def q11EdgeS003G014082P07LogH1 : Rat := ((101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273 : Rat) / 303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459)
def q11EdgeS003G014082P07LogH2 : Rat := ((77037659975899843562698872244195986396275721399192871161566191739618008736 : Rat) / 382225794528272820025410159915773864541383133513319272422364126251691698055)
def q11EdgeS003G014082P07LogH3 : Rat := ((19420835830684090551799829748634981031960137100719 : Rat) / 134807717997208789231544828701162708382457525426933)
def q11EdgeS003G014082P07LogH4 : Rat := ((543810524604241721886964 : Rat) / 4851582785372436530857451)
def q11EdgeS003G014082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P07LogP1 : Rat := ((42711936065738966125225 : Rat) / 3969476824395629888883369)
def q11EdgeS003G014082P07LogP2 : Rat := ((1824309482483773032015168038413480050381300625 : Rat) / 15756746259414014325764979978057978901845684790161)
def q11EdgeS003G014082P07LogP3 : Rat := ((77919789979968254052885314133354622544812764475782648131652120765625 : Rat) / 62546039104626461458703480713490268743135421847634062760023220659367732409)
def q11EdgeS003G014082P07LogP4 : Rat := ((3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625 : Rat) / 248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921)
def q11EdgeS003G014082P07LogP5 : Rat := ((142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625 : Rat) / 985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849)
def q11EdgeS003G014082P07LogP6 : Rat := ((6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625 : Rat) / 3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281)
theorem q11EdgeS003G014082P07LogH6_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 6 0 = q11EdgeS003G014082P07LogH6 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P07LogH5_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 5 1 = q11EdgeS003G014082P07LogH5 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42711936065738966125225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3969476824395629888883369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH6)) = q11EdgeS003G014082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 5 0 q11EdgeS003G014082P07LogH6 q11EdgeS003G014082P07LogH5 q11EdgeS003G014082P07LogH6_exact hBridge32
theorem q11EdgeS003G014082P07LogH4_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 4 2 = q11EdgeS003G014082P07LogH4 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH4 = N3.frac (543810524604241721886964) (4851582785372436530857451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43664245068351928777717059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42711936065738966125225 : Int) * (1 : Int) * (43664245068351928777717059 : Int) = (42711936065738966125225 : Int) * 3969476824395629888883369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH5) = N3.frac (42711936065738966125225) (43664245068351928777717059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43664245068351928777717059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4851582785372436530857451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43664245068351928777717059 + (42711936065738966125225 : Int) * 9) * (4851582785372436530857451 : Int) = (543810524604241721886964 : Int) * 9 * 43664245068351928777717059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH5)) = N3.frac (543810524604241721886964) (4851582785372436530857451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4851582785372436530857451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4851582785372436530857451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (543810524604241721886964 : Int) * 4851582785372436530857451 = (543810524604241721886964 : Int) * 4851582785372436530857451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH5)) = q11EdgeS003G014082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 4 1 q11EdgeS003G014082P07LogH5 q11EdgeS003G014082P07LogH4 q11EdgeS003G014082P07LogH5_exact hBridge32
theorem q11EdgeS003G014082P07LogH3_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 3 3 = q11EdgeS003G014082P07LogH3 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH3 = N3.frac (19420835830684090551799829748634981031960137100719) (134807717997208789231544828701162708382457525426933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P07LogH4 = N3.frac (543810524604241721886964) (4851582785372436530857451) := rfl
  have hInt19 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4851582785372436530857451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19258245428172684175934975528737529768922503632419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42711936065738966125225 : Int) * (543810524604241721886964 : Int) * (19258245428172684175934975528737529768922503632419 : Int) = (23227200358772339409264888556778751862519066900 : Int) * 3969476824395629888883369 * 4851582785372436530857451 := rfl
  have hBridge23 : ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH4) = N3.frac (23227200358772339409264888556778751862519066900) (19258245428172684175934975528737529768922503632419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19258245428172684175934975528737529768922503632419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134807717997208789231544828701162708382457525426933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19258245428172684175934975528737529768922503632419 + (23227200358772339409264888556778751862519066900 : Int) * 7) * (134807717997208789231544828701162708382457525426933 : Int) = (19420835830684090551799829748634981031960137100719 : Int) * 7 * 19258245428172684175934975528737529768922503632419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH4)) = N3.frac (19420835830684090551799829748634981031960137100719) (134807717997208789231544828701162708382457525426933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134807717997208789231544828701162708382457525426933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134807717997208789231544828701162708382457525426933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19420835830684090551799829748634981031960137100719 : Int) * 134807717997208789231544828701162708382457525426933 = (19420835830684090551799829748634981031960137100719 : Int) * 134807717997208789231544828701162708382457525426933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH4)) = q11EdgeS003G014082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 3 2 q11EdgeS003G014082P07LogH4 q11EdgeS003G014082P07LogH3 q11EdgeS003G014082P07LogH4_exact hBridge32
theorem q11EdgeS003G014082P07LogH2_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 2 4 = q11EdgeS003G014082P07LogH2 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH2 = N3.frac (77037659975899843562698872244195986396275721399192871161566191739618008736) (382225794528272820025410159915773864541383133513319272422364126251691698055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P07LogH3 = N3.frac (19420835830684090551799829748634981031960137100719) (134807717997208789231544828701162708382457525426933) := rfl
  have hInt19 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134807717997208789231544828701162708382457525426933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76445158905654564005082031983154772908276626702663854484472825250338339611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42711936065738966125225 : Int) * (19420835830684090551799829748634981031960137100719 : Int) * (76445158905654564005082031983154772908276626702663854484472825250338339611 : Int) = (118500214049055911523368052208242697599818939305803335418673297855933825 : Int) * 3969476824395629888883369 * 134807717997208789231544828701162708382457525426933 := rfl
  have hBridge23 : ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH3) = N3.frac (118500214049055911523368052208242697599818939305803335418673297855933825) (76445158905654564005082031983154772908276626702663854484472825250338339611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76445158905654564005082031983154772908276626702663854484472825250338339611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382225794528272820025410159915773864541383133513319272422364126251691698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76445158905654564005082031983154772908276626702663854484472825250338339611 + (118500214049055911523368052208242697599818939305803335418673297855933825 : Int) * 5) * (382225794528272820025410159915773864541383133513319272422364126251691698055 : Int) = (77037659975899843562698872244195986396275721399192871161566191739618008736 : Int) * 5 * 76445158905654564005082031983154772908276626702663854484472825250338339611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH3)) = N3.frac (77037659975899843562698872244195986396275721399192871161566191739618008736) (382225794528272820025410159915773864541383133513319272422364126251691698055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382225794528272820025410159915773864541383133513319272422364126251691698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382225794528272820025410159915773864541383133513319272422364126251691698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77037659975899843562698872244195986396275721399192871161566191739618008736 : Int) * 382225794528272820025410159915773864541383133513319272422364126251691698055 = (77037659975899843562698872244195986396275721399192871161566191739618008736 : Int) * 382225794528272820025410159915773864541383133513319272422364126251691698055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH3)) = q11EdgeS003G014082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 2 3 q11EdgeS003G014082P07LogH3 q11EdgeS003G014082P07LogH2 q11EdgeS003G014082P07LogH3_exact hBridge32
theorem q11EdgeS003G014082P07LogH1_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 1 5 = q11EdgeS003G014082P07LogH1 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH1 = N3.frac (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273) (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P07LogH2 = N3.frac (77037659975899843562698872244195986396275721399192871161566191739618008736) (382225794528272820025410159915773864541383133513319272422364126251691698055) := rfl
  have hInt19 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382225794528272820025410159915773864541383133513319272422364126251691698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42711936065738966125225 : Int) * (77037659975899843562698872244195986396275721399192871161566191739618008736 : Int) * (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) = (658085521508954356036457564884382656650621834915366187373940127658560146061365677175454423993120 : Int) * 3969476824395629888883369 * 382225794528272820025410159915773864541383133513319272422364126251691698055 := rfl
  have hBridge23 : ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH2) = N3.frac (658085521508954356036457564884382656650621834915366187373940127658560146061365677175454423993120) (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 + (658085521508954356036457564884382656650621834915366187373940127658560146061365677175454423993120 : Int) * 3) * (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) = (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273 : Int) * 3 * 303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH2)) = N3.frac (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273) (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273 : Int) * 303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 = (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273 : Int) * 303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH2)) = q11EdgeS003G014082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 1 4 q11EdgeS003G014082P07LogH2 q11EdgeS003G014082P07LogH1 q11EdgeS003G014082P07LogH2_exact hBridge32
theorem q11EdgeS003G014082P07LogH0_exact : hsum (q11EdgeS003G014082P07LogY ^ 2) 0 6 = q11EdgeS003G014082P07LogH0 := by
  have hBridge1 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt2 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge6 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge8 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P07LogH0 = N3.frac (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796) (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P07LogH1 = N3.frac (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273) (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459) := rfl
  have hInt19 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42711936065738966125225 : Int) * (101807181059254615719874239390653793243084087728388057561783097859013821915872992308832795187936273 : Int) * (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) = (4348381808435994181290849857199321216255142057146051934925920358283431862488835493475993933892058148872821038323037786425 : Int) * 3969476824395629888883369 * 303447286613236984091513345477308231759300397680418074123227473194065785309434879894972022291829459 := rfl
  have hBridge23 : ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH1) = N3.frac (4348381808435994181290849857199321216255142057146051934925920358283431862488835493475993933892058148872821038323037786425) (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 + (4348381808435994181290849857199321216255142057146051934925920358283431862488835493475993933892058148872821038323037786425 : Int) * 1) * (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) = (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796 : Int) * 1 * 1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH1)) = N3.frac (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796) (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796 : Int) * 1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 = (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796 : Int) * 1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P07LogY ^ 2) * q11EdgeS003G014082P07LogH1)) = q11EdgeS003G014082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 0 5 q11EdgeS003G014082P07LogH1 q11EdgeS003G014082P07LogH0 q11EdgeS003G014082P07LogH1_exact hBridge32
theorem q11EdgeS003G014082P07LogP0_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P07LogP0 := by
  have hBridge1 : q11EdgeS003G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P07LogP1_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P07LogP1 := by
  have hBridge1 : q11EdgeS003G014082P07LogP1 = N3.frac (42711936065738966125225) (3969476824395629888883369) := rfl
  have hBridge2 : q11EdgeS003G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt4 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge8 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge10 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42711936065738966125225 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1 * 3969476824395629888883369 := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogP0 * (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42711936065738966125225 : Int) * 3969476824395629888883369 = (42711936065738966125225 : Int) * 3969476824395629888883369 := rfl
  have hBridge19 : (q11EdgeS003G014082P07LogP0 * (q11EdgeS003G014082P07LogY ^ 2)) = q11EdgeS003G014082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 0 q11EdgeS003G014082P07LogP0 q11EdgeS003G014082P07LogP1 q11EdgeS003G014082P07LogP0_exact hBridge19
theorem q11EdgeS003G014082P07LogP2_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P07LogP2 := by
  have hBridge1 : q11EdgeS003G014082P07LogP2 = N3.frac (1824309482483773032015168038413480050381300625) (15756746259414014325764979978057978901845684790161) := rfl
  have hBridge2 : q11EdgeS003G014082P07LogP1 = N3.frac (42711936065738966125225) (3969476824395629888883369) := rfl
  have hBridge3 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt4 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge8 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge10 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge9.trans hBridge8
  have hInt11 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15756746259414014325764979978057978901845684790161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42711936065738966125225 : Int) * (42711936065738966125225 : Int) * (15756746259414014325764979978057978901845684790161 : Int) = (1824309482483773032015168038413480050381300625 : Int) * 3969476824395629888883369 * 3969476824395629888883369 := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogP1 * (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (1824309482483773032015168038413480050381300625) (15756746259414014325764979978057978901845684790161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15756746259414014325764979978057978901845684790161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15756746259414014325764979978057978901845684790161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1824309482483773032015168038413480050381300625 : Int) * 15756746259414014325764979978057978901845684790161 = (1824309482483773032015168038413480050381300625 : Int) * 15756746259414014325764979978057978901845684790161 := rfl
  have hBridge19 : (q11EdgeS003G014082P07LogP1 * (q11EdgeS003G014082P07LogY ^ 2)) = q11EdgeS003G014082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 1 q11EdgeS003G014082P07LogP1 q11EdgeS003G014082P07LogP2 q11EdgeS003G014082P07LogP1_exact hBridge19
theorem q11EdgeS003G014082P07LogP3_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P07LogP3 := by
  have hBridge1 : q11EdgeS003G014082P07LogP3 = N3.frac (77919789979968254052885314133354622544812764475782648131652120765625) (62546039104626461458703480713490268743135421847634062760023220659367732409) := rfl
  have hBridge2 : q11EdgeS003G014082P07LogP2 = N3.frac (1824309482483773032015168038413480050381300625) (15756746259414014325764979978057978901845684790161) := rfl
  have hBridge3 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt4 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge8 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge10 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge9.trans hBridge8
  have hInt11 : (15756746259414014325764979978057978901845684790161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62546039104626461458703480713490268743135421847634062760023220659367732409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1824309482483773032015168038413480050381300625 : Int) * (42711936065738966125225 : Int) * (62546039104626461458703480713490268743135421847634062760023220659367732409 : Int) = (77919789979968254052885314133354622544812764475782648131652120765625 : Int) * 15756746259414014325764979978057978901845684790161 * 3969476824395629888883369 := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogP2 * (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (77919789979968254052885314133354622544812764475782648131652120765625) (62546039104626461458703480713490268743135421847634062760023220659367732409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62546039104626461458703480713490268743135421847634062760023220659367732409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62546039104626461458703480713490268743135421847634062760023220659367732409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77919789979968254052885314133354622544812764475782648131652120765625 : Int) * 62546039104626461458703480713490268743135421847634062760023220659367732409 = (77919789979968254052885314133354622544812764475782648131652120765625 : Int) * 62546039104626461458703480713490268743135421847634062760023220659367732409 := rfl
  have hBridge19 : (q11EdgeS003G014082P07LogP2 * (q11EdgeS003G014082P07LogY ^ 2)) = q11EdgeS003G014082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 2 q11EdgeS003G014082P07LogP2 q11EdgeS003G014082P07LogP3 q11EdgeS003G014082P07LogP2_exact hBridge19
theorem q11EdgeS003G014082P07LogP4_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P07LogP4 := by
  have hBridge1 : q11EdgeS003G014082P07LogP4 = N3.frac (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625) (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921) := rfl
  have hBridge2 : q11EdgeS003G014082P07LogP3 = N3.frac (77919789979968254052885314133354622544812764475782648131652120765625) (62546039104626461458703480713490268743135421847634062760023220659367732409) := rfl
  have hBridge3 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt4 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge8 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge10 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge9.trans hBridge8
  have hInt11 : (62546039104626461458703480713490268743135421847634062760023220659367732409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77919789979968254052885314133354622544812764475782648131652120765625 : Int) * (42711936065738966125225 : Int) * (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 : Int) = (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625 : Int) * 62546039104626461458703480713490268743135421847634062760023220659367732409 * 3969476824395629888883369 := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogP3 * (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625) (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625 : Int) * 248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 = (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625 : Int) * 248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 := rfl
  have hBridge19 : (q11EdgeS003G014082P07LogP3 * (q11EdgeS003G014082P07LogY ^ 2)) = q11EdgeS003G014082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 3 q11EdgeS003G014082P07LogP3 q11EdgeS003G014082P07LogP4 q11EdgeS003G014082P07LogP3_exact hBridge19
theorem q11EdgeS003G014082P07LogP5_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P07LogP5 := by
  have hBridge1 : q11EdgeS003G014082P07LogP5 = N3.frac (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625) (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849) := rfl
  have hBridge2 : q11EdgeS003G014082P07LogP4 = N3.frac (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625) (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921) := rfl
  have hBridge3 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt4 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge8 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge10 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge9.trans hBridge8
  have hInt11 : (248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3328105087880211783116357587107252584922682388038314425323306716802170403125452666625390625 : Int) * (42711936065738966125225 : Int) * (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 : Int) = (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625 : Int) * 248275052683557532438510919026888553257609416283978424282640659886053824344083083550431654602405921 * 3969476824395629888883369 := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogP4 * (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625) (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625 : Int) * 985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 = (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625 : Int) * 985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 := rfl
  have hBridge19 : (q11EdgeS003G014082P07LogP4 * (q11EdgeS003G014082P07LogY ^ 2)) = q11EdgeS003G014082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 4 q11EdgeS003G014082P07LogP4 q11EdgeS003G014082P07LogP5 q11EdgeS003G014082P07LogP4_exact hBridge19
theorem q11EdgeS003G014082P07LogP6_exact : (q11EdgeS003G014082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P07LogP6 := by
  have hBridge1 : q11EdgeS003G014082P07LogP6 = N3.frac (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625) (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281) := rfl
  have hBridge2 : q11EdgeS003G014082P07LogP5 = N3.frac (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625) (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849) := rfl
  have hBridge3 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hInt4 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge8 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge10 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge9.trans hBridge8
  have hInt11 : (985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142149811733600168980257959926524523546483769985369686365278316542160750093929126736755235667280699211758291015625 : Int) * (42711936065738966125225 : Int) * (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 : Int) = (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625 : Int) * 985522067702985662391005749162400720641030218927074120620777857584476477845502366053998832704983485344740703350239564027849 * 3969476824395629888883369 := rfl
  have hBridge15 : (q11EdgeS003G014082P07LogP5 * (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625) (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625 : Int) * 3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 = (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625 : Int) * 3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 := rfl
  have hBridge19 : (q11EdgeS003G014082P07LogP5 * (q11EdgeS003G014082P07LogY ^ 2)) = q11EdgeS003G014082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07LogY ^ 2) 5 q11EdgeS003G014082P07LogP5 q11EdgeS003G014082P07LogP6 q11EdgeS003G014082P07LogP5_exact hBridge19
def q11EdgeS003G014082P07LogPositive : QI := ⟨((266596665601 : Rat) / 549755813888), ((533193331205 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P07LogPositive_exact : logPos q11EdgeS003G014082P07LogArgument q11EdgeS003G014082P07LogK = q11EdgeS003G014082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P07LogArgument q11EdgeS003G014082P07LogK q11EdgeS003G014082P07LogDown q11EdgeS003G014082P07LogUp q11EdgeS003G014082P07LogY q11EdgeS003G014082P07LogH0 q11EdgeS003G014082P07LogP6 q11EdgeS003G014082P07LogPositive
    q11EdgeS003G014082P07LogDown_exact q11EdgeS003G014082P07LogUp_exact q11EdgeS003G014082P07LogY_exact q11EdgeS003G014082P07LogH0_exact q11EdgeS003G014082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P07LogDown = N3.frac (892842965261) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P07LogUp = N3.frac (446421482631) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082P07LogY = N3.frac (-206668662515) (1992354593037) := rfl
  have hBridge7 : q11EdgeS003G014082P07LogH0 = N3.frac (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796) (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371) := rfl
  have hBridge8 : q11EdgeS003G014082P07LogP6 = N3.frac (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625) (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (892842965261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892842965260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1992354593037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1992354593036 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-206668662515 : Int) * 1 < (0 : Int) * 1992354593037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206668662514 rfl
  have hBridge16 : q11EdgeS003G014082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082P07LogY) = N3.frac (206668662515) (1992354593037) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-206668662515) (1992354593037))
  have hInt18 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-206668662515 : Int) * (1208875353445418470436964543277911313110847631856903310471432190739310238118102838448363456128871873570222569577504727153796 : Int) * (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) = (-249836652443912532339684529775723765023406264013821313044806684976609615945514484231348393368756829586560076385449430591965022025156940 : Int) * 1992354593037 * 1204526971636982476255673693420711991894592489799757258536506270381026806255614002954887462194979815421349748539181689367371 := rfl
  have hBridge22 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0) = N3.frac (-249836652443912532339684529775723765023406264013821313044806684976609615945514484231348393368756829586560076385449430591965022025156940) (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-249836652443912532339684529775723765023406264013821313044806684976609615945514484231348393368756829586560076385449430591965022025156940 : Int) * (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) = (-499673304887825064679369059551447530046812528027642626089613369953219231891028968462696786737513659173120152770898861183930044050313880 : Int) * 1 * 2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) = N3.frac (-499673304887825064679369059551447530046812528027642626089613369953219231891028968462696786737513659173120152770898861183930044050313880) (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7794105129739122911037116697067965512361397026329545937319634685806092704913352482865975669767159764632807677472431177656135881672324139457415296913542110534397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206668662515 : Int) * (6071493670522361125336215988399794011539868992041360416102308484152125066518215155667562072955328802231398157701980652086709336181640625 : Int) * (7794105129739122911037116697067965512361397026329545937319634685806092704913352482865975669767159764632807677472431177656135881672324139457415296913542110534397 : Int) = (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * 1992354593037 * 3912007007677462488602826025652985231134624926064837703845038236506239374108553389433704683089067314112650120434793066577405449938880502186628943281 := rfl
  have hBridge32 : ((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) = N3.frac (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875) (7794105129739122911037116697067965512361397026329545937319634685806092704913352482865975669767159764632807677472431177656135881672324139457415296913542110534397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1992354593037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-206668662515 : Int) * (-206668662515 : Int) * (3969476824395629888883369 : Int) = (42711936065738966125225 : Int) * 1992354593037 * 1992354593037 := rfl
  have hBridge37 : (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) = N3.frac (42711936065738966125225) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082P07LogY ^ 2) = (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogY) := pow_two q11EdgeS003G014082P07LogY
  have hBridge39 : (q11EdgeS003G014082P07LogY ^ 2) = N3.frac (42711936065738966125225) (3969476824395629888883369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3969476824395629888883369 - (42711936065738966125225 : Int) * 1) * (3969476824395629888883369 : Int) = (3926764888329890922758144 : Int) * 1 * 3969476824395629888883369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2)) = N3.frac (3926764888329890922758144) (3969476824395629888883369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7794105129739122911037116697067965512361397026329545937319634685806092704913352482865975669767159764632807677472431177656135881672324139457415296913542110534397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3969476824395629888883369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7710239841007590588401068013674668729947112733690472584358747969296432272896507329034300538243451517201792849253322639763601084943983103908630883291962091241472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3926764888329890922758144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * 3969476824395629888883369 * (7710239841007590588401068013674668729947112733690472584358747969296432272896507329034300538243451517201792849253322639763601084943983103908630883291962091241472 : Int) = (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * 7794105129739122911037116697067965512361397026329545937319634685806092704913352482865975669767159764632807677472431177656135881672324139457415296913542110534397 * (3926764888329890922758144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))) = N3.frac (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875) (7710239841007590588401068013674668729947112733690472584358747969296432272896507329034300538243451517201792849253322639763601084943983103908630883291962091241472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7710239841007590588401068013674668729947112733690472584358747969296432272896507329034300538243451517201792849253322639763601084943983103908630883291962091241472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * (3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 : Int) = (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * 1 * 7710239841007590588401068013674668729947112733690472584358747969296432272896507329034300538243451517201792849253322639763601084943983103908630883291962091241472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2)))) = N3.frac (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875) (3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G014082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G014082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((446421482631 : Int) * 1099511627776 - (892842965261 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G014082P07LogUp - q11EdgeS003G014082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (892842965261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (892842965261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (892842965261 : Int) = (1 : Int) * 1099511627776 * (892842965261 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082P07LogUp - q11EdgeS003G014082P07LogDown) / q11EdgeS003G014082P07LogDown) = N3.frac (1) (892842965261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-499673304887825064679369059551447530046812528027642626089613369953219231891028968462696786737513659173120152770898861183930044050313880 : Int) * 3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 - (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * 2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727) * (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) = (-8829448151725508348573398052189805810662708915045236731269650223281643929785813930469157994805463228330369042737148065341123551315217847648279472921591893464865 : Int) * 2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 * 3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) = N3.frac (-8829448151725508348573398052189805810662708915045236731269650223281643929785813930469157994805463228330369042737148065341123551315217847648279472921591893464865) (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8829448151725508348573398052189805810662708915045236731269650223281643929785813930469157994805463228330369042737148065341123551315217847648279472921591893464865 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096) * (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 : Int) = (9805856889757652233891580842185495244158600801521040020028371037545587855058227665180952581459576108867582864565950022112893117689471083936398263992022861921750590887118499691 : Int) * 42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogK : Rat) * L2.lo)) = N3.frac (9805856889757652233891580842185495244158600801521040020028371037545587855058227665180952581459576108867582864565950022112893117689471083936398263992022861921750590887118499691) (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-499673304887825064679369059551447530046812528027642626089613369953219231891028968462696786737513659173120152770898861183930044050313880 : Int) * 3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 + (1254787476355144455173066038013744183466451200183509136756927963823656761292324934106817575588418656899220004790703387333167762316223165067138671875 : Int) * 2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727) * (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) = (-8829448151697903024093584874175998357826406543008974804865613022272991514581693481720726846255113241667423832285365225235728076793888156877322563290114842683615 : Int) * 2399844844377890263179073277017489345037936462615951946452887744532789349503591682653743325211612732898232654932023619968530598691595727 * 3855119920503795294200534006837334364973556366845236292179373984648216136448253664517150269121725758600896424626661319881800542471991551954315441645981045620736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) = N3.frac (-8829448151697903024093584874175998357826406543008974804865613022272991514581693481720726846255113241667423832285365225235728076793888156877322563290114842683615) (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (892842965261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8829448151697903024093584874175998357826406543008974804865613022272991514581693481720726846255113241667423832285365225235728076793888156877322563290114842683615 : Int) * 892842965261 + (1 : Int) * 42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096) * (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) = (-8829448151650407192491052914720009327709338261965673647552920305748803731102526609399715461421157943023527757684438078769326463503505133141001879085230312646879 : Int) * 42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 * 892842965261 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogUp - q11EdgeS003G014082P07LogDown) / q11EdgeS003G014082P07LogDown)) = N3.frac (-8829448151650407192491052914720009327709338261965673647552920305748803731102526609399715461421157943023527757684438078769326463503505133141001879085230312646879) (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8829448151650407192491052914720009327709338261965673647552920305748803731102526609399715461421157943023527757684438078769326463503505133141001879085230312646879 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096) * (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 : Int) = (9805856889793463255755876542542616821988713510163414898783673007821532468465963697142666806697058215847205675889616103501560676589639497587853857007480724723056108969787658389 : Int) * 42406319125541748236205874075210678014709120035297599213973113831130377500930790309688652960338983344609860670893274518699805967191907071497469858105791501828096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogUp - q11EdgeS003G014082P07LogDown) / q11EdgeS003G014082P07LogDown)) + ((q11EdgeS003G014082P07LogK : Rat) * L2.hi)) = N3.frac (9805856889793463255755876542542616821988713510163414898783673007821532468465963697142666806697058215847205675889616103501560676589639497587853857007480724723056108969787658389) (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (533193331202 : Int) * 20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 ≤ (9805856889757652233891580842185495244158600801521040020028371037545587855058227665180952581459576108867582864565950022112893117689471083936398263992022861921750590887118499691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16655938294152085004789466388790547628467687763031312144968778905723885405089379512813483399348478205496818211353227410403346637775412666235817442059797229785493465454363017216 rfl
  have hInt115 : (9805856889757652233891580842185495244158600801521040020028371037545587855058227665180952581459576108867582864565950022112893117689471083936398263992022861921750590887118499691 : Int) * 1099511627776 < ((533193331202 : Int)+1) * 20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3564970407526071006890122918618108498846460203018644755615019422261104476869958823028960524763356961725138361605372881182483081382715629422995013167955218214506534545636982783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogK : Rat) * L2.lo))) = N3.frac (533193331202) 1099511627776 := root129_rdn_cert (533193331202 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((533193331205 : Int)-1) * 20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 < (9805856889793463255755876542542616821988713510163414898783673007821532468465963697142666806697058215847205675889616103501560676589639497587853857007480724723056108969787658389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15588755833129464656886978327893933642761417821584108472325012033712784534322273143327247163964056012038323404969193033280215973910795063123643590205801778752062680364811812863 rfl
  have hInt119 : (9805856889793463255755876542542616821988713510163414898783673007821532468465963697142666806697058215847205675889616103501560676589639497587853857007480724723056108969787658389 : Int) * 1099511627776 ≤ (533193331205 : Int) * 20220908701678156011679589307408656127314147966049956900583798327984989881959338335842443924111835167221956572958600291585829719158128295658812455227752448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4632152868548691354792610979514722484552730144465848428258786294272205347637065192515196760147779155183633167989407258305613745247333232535168865021950669247937319635188187136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogUp - q11EdgeS003G014082P07LogDown) / q11EdgeS003G014082P07LogDown)) + ((q11EdgeS003G014082P07LogK : Rat) * L2.hi))) = N3.frac (533193331205) 1099511627776 := root129_rup_cert (533193331205 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082P07LogPositive.lo = N3.frac (266596665601) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G014082P07LogPositive.hi = N3.frac (533193331205) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (533193331202 : Int) * 549755813888 = (266596665601 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogK : Rat) * L2.lo))) = q11EdgeS003G014082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (533193331205 : Int) * 1099511627776 = (533193331205 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082P07LogY * q11EdgeS003G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P07LogY) * q11EdgeS003G014082P07LogP6) / ((1 : Rat) - (q11EdgeS003G014082P07LogY ^ 2))))) + ((q11EdgeS003G014082P07LogUp - q11EdgeS003G014082P07LogDown) / q11EdgeS003G014082P07LogDown)) + ((q11EdgeS003G014082P07LogK : Rat) * L2.hi))) = q11EdgeS003G014082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082P07LogValue : QI := ⟨((266596665601 : Rat) / 549755813888), ((533193331205 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P07LogValue_exact : logI q11EdgeS003G014082P07LogArgument = q11EdgeS003G014082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P07LogArgument q11EdgeS003G014082P07LogK q11EdgeS003G014082P07LogPositive q11EdgeS003G014082P07LogValue q11EdgeS003G014082P07LogK_exact q11EdgeS003G014082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P07LogArgument = N3.frac (1043834580854672339459655858449926240889) (642726830909350619831181645559969140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (642726830909350619831181645559969140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642726830909350619831181645559969140624 rfl
  have hInt7 : (0 : Int) * 642726830909350619831181645559969140625 < (1043834580854672339459655858449926240889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043834580854672339459655858449926240888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P07LogPositive.lo = N3.frac (266596665601) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G014082P07LogPositive.hi = N3.frac (533193331205) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082P07LogValue.lo = N3.frac (266596665601) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G014082P07LogValue.hi = N3.frac (533193331205) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (266596665601 : Int) * 549755813888 = (266596665601 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G014082P07LogPositive.lo = q11EdgeS003G014082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (533193331205 : Int) * 1099511627776 = (533193331205 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082P07LogPositive.hi = q11EdgeS003G014082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P07AtanMagnitude : Rat := ((31586055988636899083 : Rat) / 6793794811250000000)
def q11EdgeS003G014082P07AtanReduced : Rat := ((6793794811250000000 : Rat) / 31586055988636899083)
def q11EdgeS003G014082P07AtanRatio : Rat := ((-4410876743636899083 : Rat) / 133138018765797596332)
def q11EdgeS003G014082P07AtanDown : Rat := ((-36426937349 : Rat) / 1099511627776)
def q11EdgeS003G014082P07AtanUp : Rat := ((-9106734337 : Rat) / 274877906944)
def q11EdgeS003G014082P07AtanIndex : Nat := 1
theorem q11EdgeS003G014082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P07AtanArgument = q11EdgeS003G014082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P07AtanArgument = N3.frac (31586055988636899083) (6793794811250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6793794811250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6793794811249999999 rfl
  have hInt5 : (0 : Int) * 6793794811250000000 ≤ (31586055988636899083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31586055988636899083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P07AtanMagnitude = N3.frac (31586055988636899083) (6793794811250000000) := rfl
  have hInt8 : (6793794811250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6793794811250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31586055988636899083 : Int) * 6793794811250000000 = (31586055988636899083 : Int) * 6793794811250000000 := rfl
  have hBridge11 : q11EdgeS003G014082P07AtanArgument = q11EdgeS003G014082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P07AtanMagnitude = q11EdgeS003G014082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P07AtanMagnitude = N3.frac (31586055988636899083) (6793794811250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6793794811250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6793794811249999999 rfl
  have hInt5 : (1 : Int) * 6793794811250000000 < (31586055988636899083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24792261177386899082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6793794811250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6793794811250000000 * (31586055988636899083 : Int) = (6793794811250000000 : Int) * 1 * (31586055988636899083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P07AtanMagnitude) = N3.frac (6793794811250000000) (31586055988636899083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P07AtanReduced = N3.frac (6793794811250000000) (31586055988636899083) := rfl
  have hInt14 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6793794811250000000 : Int) * 31586055988636899083 = (6793794811250000000 : Int) * 31586055988636899083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P07AtanMagnitude) = q11EdgeS003G014082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P07AtanIndex_exact : atIdx q11EdgeS003G014082P07AtanReduced = q11EdgeS003G014082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P07AtanReduced = N3.frac (6793794811250000000) (31586055988636899083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (31586055988636899083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31586055988636899082 rfl
  have hInt12 : (1 : Int) * 31586055988636899083 ≤ (6793794811250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22764302501363100917 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (31586055988636899083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31586055988636899082 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6793794811250000000 : Int) * 8 < (3 : Int) * 31586055988636899083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40407809475910697248 rfl
  have hBridge25 : q11EdgeS003G014082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P07AtanIndex]
theorem q11EdgeS003G014082P07AtanRatio_exact : (q11EdgeS003G014082P07AtanReduced - (q11EdgeS003G014082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P07AtanReduced * ((q11EdgeS003G014082P07AtanIndex : Rat) / 4)) = q11EdgeS003G014082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P07AtanReduced = N3.frac (6793794811250000000) (31586055988636899083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126344223954547596332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6793794811250000000 : Int) * 4 - (1 : Int) * 31586055988636899083) * (126344223954547596332 : Int) = (-4410876743636899083 : Int) * 31586055988636899083 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P07AtanReduced - ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4410876743636899083) (126344223954547596332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6793794811250000000 : Int) * (1 : Int) * (31586055988636899083 : Int) = (1698448702812500000 : Int) * 31586055988636899083 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P07AtanReduced * ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1698448702812500000) (31586055988636899083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 31586055988636899083 + (1698448702812500000 : Int) * 1) * (31586055988636899083 : Int) = (33284504691449399083 : Int) * 1 * 31586055988636899083 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P07AtanReduced * ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33284504691449399083) (31586055988636899083) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (126344223954547596332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31586055988636899083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133138018765797596332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33284504691449399083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4410876743636899083 : Int) * 31586055988636899083 * (133138018765797596332 : Int) = (-4410876743636899083 : Int) * 126344223954547596332 * (33284504691449399083 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P07AtanReduced - ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P07AtanReduced * ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4410876743636899083) (133138018765797596332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P07AtanRatio = N3.frac (-4410876743636899083) (133138018765797596332) := rfl
  have hInt35 : (133138018765797596332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (133138018765797596332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4410876743636899083 : Int) * 133138018765797596332 = (-4410876743636899083 : Int) * 133138018765797596332 := rfl
  have hBridge38 : ((q11EdgeS003G014082P07AtanReduced - ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P07AtanReduced * ((q11EdgeS003G014082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P07AtanDown_exact : rdn q11EdgeS003G014082P07AtanRatio = q11EdgeS003G014082P07AtanDown := by
  have hBridge1 : q11EdgeS003G014082P07AtanRatio = N3.frac (-4410876743636899083) (133138018765797596332) := rfl
  have hInt2 : 0 < (133138018765797596332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-36426937349 : Int) * 133138018765797596332 ≤ (-4410876743636899083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36186184554184474460 rfl
  have hInt4 : (-4410876743636899083 : Int) * 1099511627776 < ((-36426937349 : Int)+1) * 133138018765797596332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96951834211613121871 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P07AtanRatio) = N3.frac (-36426937349) 1099511627776 := root129_rdn_cert (-36426937349 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36426937349 : Int) * 1099511627776 = (-36426937349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P07AtanRatio) = q11EdgeS003G014082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P07AtanUp_exact : rup q11EdgeS003G014082P07AtanRatio = q11EdgeS003G014082P07AtanUp := by
  have hBridge1 : q11EdgeS003G014082P07AtanRatio = N3.frac (-4410876743636899083) (133138018765797596332) := rfl
  have hInt2 : 0 < (133138018765797596332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-36426937348 : Int)-1) * 133138018765797596332 < (-4410876743636899083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36186184554184474459 rfl
  have hInt4 : (-4410876743636899083 : Int) * 1099511627776 ≤ (-36426937348 : Int) * 133138018765797596332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96951834211613121872 rfl
  have hBridge5 : (rup q11EdgeS003G014082P07AtanRatio) = N3.frac (-36426937348) 1099511627776 := root129_rup_cert (-36426937348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P07AtanUp = N3.frac (-9106734337) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36426937348 : Int) * 274877906944 = (-9106734337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P07AtanRatio) = q11EdgeS003G014082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P07AtanH0 : Rat := ((813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G014082P07AtanH1 : Rat := ((224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G014082P07AtanH2 : Rat := ((111224171089564687847110954675124514337294755219814359879440723668637023463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G014082P07AtanH3 : Rat := ((13142295770236534282801853666057636225809469121485 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G014082P07AtanH4 : Rat := ((1207840156352660834676157 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G014082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P07AtanP1 : Rat := ((1326921764627971147801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082P07AtanP2 : Rat := ((1760721369443408862756763044398505387135601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082P07AtanP3 : Rat := ((2336339506560026005669563953862775657327783137728589219599963401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082P07AtanP4 : Rat := ((3100139740814673080916253302655134298796024564504164793989202250634983226983561631201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082P07AtanP5 : Rat := ((4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082P07AtanP6 : Rat := ((5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082P07AtanH6_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 6 0 = q11EdgeS003G014082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P07AtanH5_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 5 1 = q11EdgeS003G014082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1326921764627971147801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH6)) = q11EdgeS003G014082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P07AtanDown ^ 2) 5 0 q11EdgeS003G014082P07AtanH6 q11EdgeS003G014082P07AtanH5 q11EdgeS003G014082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a92646d3fcc34297 : q11EdgeS003G014082P07AtanH4 = N3.frac (1207840156352660834676157) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanH4_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 4 2 = q11EdgeS003G014082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH4 = N3.frac (1207840156352660834676157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a92646d3fcc34297
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1326921764627971147801 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-120629251329815558891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH5) = N3.frac (-120629251329815558891) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-120629251329815558891 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207840156352660834676157 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH5)) = N3.frac (1207840156352660834676157) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207840156352660834676157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207840156352660834676157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH5)) = q11EdgeS003G014082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P07AtanDown ^ 2) 4 1 q11EdgeS003G014082P07AtanH5 q11EdgeS003G014082P07AtanH4 q11EdgeS003G014082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eaab4f2a663cceec : q11EdgeS003G014082P07AtanH3 = N3.frac (13142295770236534282801853666057636225809469121485) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanH3_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 3 3 = q11EdgeS003G014082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH3 = N3.frac (13142295770236534282801853666057636225809469121485) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eaab4f2a663cceec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P07AtanH4 = N3.frac (1207840156352660834676157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a92646d3fcc34297
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1326921764627971147801 : Int) * (1207840156352660834676157 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1602709391655997290187118341272993013417680757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH4) = N3.frac (-1602709391655997290187118341272993013417680757) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1602709391655997290187118341272993013417680757 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13142295770236534282801853666057636225809469121485 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH4)) = N3.frac (13142295770236534282801853666057636225809469121485) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13142295770236534282801853666057636225809469121485 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13142295770236534282801853666057636225809469121485 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH4)) = q11EdgeS003G014082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P07AtanDown ^ 2) 3 2 q11EdgeS003G014082P07AtanH4 q11EdgeS003G014082P07AtanH3 q11EdgeS003G014082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92ce955f39992d16 : q11EdgeS003G014082P07AtanH2 = N3.frac (111224171089564687847110954675124514337294755219814359879440723668637023463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanH2_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 2 4 = q11EdgeS003G014082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH2 = N3.frac (111224171089564687847110954675124514337294755219814359879440723668637023463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92ce955f39992d16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P07AtanH3 = N3.frac (13142295770236534282801853666057636225809469121485) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eaab4f2a663cceec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1326921764627971147801 : Int) * (13142295770236534282801853666057636225809469121485 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-17438798294704983327357574335870431967346056669926896444093402559604485 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH3) = N3.frac (-17438798294704983327357574335870431967346056669926896444093402559604485) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-17438798294704983327357574335870431967346056669926896444093402559604485 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111224171089564687847110954675124514337294755219814359879440723668637023463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH3)) = N3.frac (111224171089564687847110954675124514337294755219814359879440723668637023463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111224171089564687847110954675124514337294755219814359879440723668637023463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111224171089564687847110954675124514337294755219814359879440723668637023463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH3)) = q11EdgeS003G014082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P07AtanDown ^ 2) 2 3 q11EdgeS003G014082P07AtanH3 q11EdgeS003G014082P07AtanH2 q11EdgeS003G014082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_804119ee6501e555 : q11EdgeS003G014082P07AtanH1 = N3.frac (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanH1_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 1 5 = q11EdgeS003G014082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH1 = N3.frac (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_804119ee6501e555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P07AtanH2 = N3.frac (111224171089564687847110954675124514337294755219814359879440723668637023463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92ce955f39992d16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1326921764627971147801 : Int) * (111224171089564687847110954675124514337294755219814359879440723668637023463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-147585773371448547972526568082028809293225275915207946460402472015458865873369407941304277854863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH2) = N3.frac (-147585773371448547972526568082028809293225275915207946460402472015458865873369407941304277854863) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-147585773371448547972526568082028809293225275915207946460402472015458865873369407941304277854863 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH2)) = N3.frac (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH2)) = q11EdgeS003G014082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P07AtanDown ^ 2) 1 4 q11EdgeS003G014082P07AtanH2 q11EdgeS003G014082P07AtanH1 q11EdgeS003G014082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd562181f8588ceb : q11EdgeS003G014082P07AtanH0 = N3.frac (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanH0_exact : hsum (-q11EdgeS003G014082P07AtanDown ^ 2) 0 6 = q11EdgeS003G014082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge8 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (-1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P07AtanH0 = N3.frac (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd562181f8588ceb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P07AtanH1 = N3.frac (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_804119ee6501e555
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1326921764627971147801 : Int) * (224131052998324110103504752579720943223990749571533332897978966349317612341093888344469714850485617 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-297404372352461551831477102826576645000867529013789078722027618078608051495449007746604285457566153671611016009731678217 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH1) = N3.frac (-297404372352461551831477102826576645000867529013789078722027618078608051495449007746604285457566153671611016009731678217) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-297404372352461551831477102826576645000867529013789078722027618078608051495449007746604285457566153671611016009731678217 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH1)) = N3.frac (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P07AtanDown ^ 2)) * q11EdgeS003G014082P07AtanH1)) = q11EdgeS003G014082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P07AtanDown ^ 2) 0 5 q11EdgeS003G014082P07AtanH1 q11EdgeS003G014082P07AtanH0 q11EdgeS003G014082P07AtanH1_exact hBridge33
theorem q11EdgeS003G014082P07AtanP0_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a87b389c43075c7 : q11EdgeS003G014082P07AtanP1 = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanP1_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP1 = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a87b389c43075c7
  have hBridge2 : q11EdgeS003G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge10 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1326921764627971147801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07AtanP0 * (q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326921764627971147801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1326921764627971147801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P07AtanP0 * (q11EdgeS003G014082P07AtanDown ^ 2)) = q11EdgeS003G014082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07AtanDown ^ 2) 0 q11EdgeS003G014082P07AtanP0 q11EdgeS003G014082P07AtanP1 q11EdgeS003G014082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44199ef9488f8f58 : q11EdgeS003G014082P07AtanP2 = N3.frac (1760721369443408862756763044398505387135601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanP2_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP2 = N3.frac (1760721369443408862756763044398505387135601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44199ef9488f8f58
  have hBridge2 : q11EdgeS003G014082P07AtanP1 = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a87b389c43075c7
  have hBridge3 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge10 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1326921764627971147801 : Int) * (1326921764627971147801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1760721369443408862756763044398505387135601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07AtanP1 * (q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (1760721369443408862756763044398505387135601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760721369443408862756763044398505387135601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1760721369443408862756763044398505387135601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P07AtanP1 * (q11EdgeS003G014082P07AtanDown ^ 2)) = q11EdgeS003G014082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07AtanDown ^ 2) 1 q11EdgeS003G014082P07AtanP1 q11EdgeS003G014082P07AtanP2 q11EdgeS003G014082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a54f6c51d7f200e8 : q11EdgeS003G014082P07AtanP3 = N3.frac (2336339506560026005669563953862775657327783137728589219599963401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanP3_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP3 = N3.frac (2336339506560026005669563953862775657327783137728589219599963401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a54f6c51d7f200e8
  have hBridge2 : q11EdgeS003G014082P07AtanP2 = N3.frac (1760721369443408862756763044398505387135601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44199ef9488f8f58
  have hBridge3 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge10 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760721369443408862756763044398505387135601 : Int) * (1326921764627971147801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2336339506560026005669563953862775657327783137728589219599963401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07AtanP2 * (q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (2336339506560026005669563953862775657327783137728589219599963401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2336339506560026005669563953862775657327783137728589219599963401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2336339506560026005669563953862775657327783137728589219599963401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P07AtanP2 * (q11EdgeS003G014082P07AtanDown ^ 2)) = q11EdgeS003G014082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07AtanDown ^ 2) 2 q11EdgeS003G014082P07AtanP2 q11EdgeS003G014082P07AtanP3 q11EdgeS003G014082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c990341d4210976 : q11EdgeS003G014082P07AtanP4 = N3.frac (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanP4_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP4 = N3.frac (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c990341d4210976
  have hBridge2 : q11EdgeS003G014082P07AtanP3 = N3.frac (2336339506560026005669563953862775657327783137728589219599963401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a54f6c51d7f200e8
  have hBridge3 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge10 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2336339506560026005669563953862775657327783137728589219599963401 : Int) * (1326921764627971147801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07AtanP3 * (q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P07AtanP3 * (q11EdgeS003G014082P07AtanDown ^ 2)) = q11EdgeS003G014082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07AtanDown ^ 2) 3 q11EdgeS003G014082P07AtanP3 q11EdgeS003G014082P07AtanP4 q11EdgeS003G014082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8c0a6cdec41776c9 : q11EdgeS003G014082P07AtanP5 = N3.frac (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanP5_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP5 = N3.frac (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c0a6cdec41776c9
  have hBridge2 : q11EdgeS003G014082P07AtanP4 = N3.frac (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c990341d4210976
  have hBridge3 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge10 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3100139740814673080916253302655134298796024564504164793989202250634983226983561631201 : Int) * (1326921764627971147801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07AtanP4 * (q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P07AtanP4 * (q11EdgeS003G014082P07AtanDown ^ 2)) = q11EdgeS003G014082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07AtanDown ^ 2) 4 q11EdgeS003G014082P07AtanP4 q11EdgeS003G014082P07AtanP5 q11EdgeS003G014082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_302cb50664035117 : q11EdgeS003G014082P07AtanP6 = N3.frac (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanP6_exact : (q11EdgeS003G014082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P07AtanP6 = N3.frac (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_302cb50664035117
  have hBridge2 : q11EdgeS003G014082P07AtanP5 = N3.frac (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c0a6cdec41776c9
  have hBridge3 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36426937349 : Int) * (-36426937349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1326921764627971147801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P07AtanDown ^ 2) = (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanDown) := pow_two q11EdgeS003G014082P07AtanDown
  have hBridge10 : (q11EdgeS003G014082P07AtanDown ^ 2) = N3.frac (1326921764627971147801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4113642895475107112995594470075533222640125717799940971934320375491596106591022896809198471068315824139001 : Int) * (1326921764627971147801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P07AtanP5 * (q11EdgeS003G014082P07AtanDown ^ 2)) = N3.frac (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P07AtanP5 * (q11EdgeS003G014082P07AtanDown ^ 2)) = q11EdgeS003G014082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P07AtanDown ^ 2) 5 q11EdgeS003G014082P07AtanP5 q11EdgeS003G014082P07AtanP6 q11EdgeS003G014082P07AtanP5_exact hBridge19
def q11EdgeS003G014082P07AtanSeries : QI := ⟨((-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111 : Rat) / (4095 * 2 ^ 520)), ((-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G014082P07AtanShifted : QI := ⟨((283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809 : Rat) / (390529632568359375 * 2 ^ 520)), ((283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G014082P07AtanPositive : QI := ⟨((1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057 : Rat) / (390529632568359375 * 2 ^ 520)), ((1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G014082P07AtanValue : QI := ⟨((1494165556181 : Rat) / 1099511627776), ((1494165556183 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_77069d975ec935b3 : q11EdgeS003G014082P07AtanSeries.lo = N3.frac (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f95f56a952695f8a : q11EdgeS003G014082P07AtanSeries.hi = N3.frac (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanSeries_exact : atser q11EdgeS003G014082P07AtanRatio = q11EdgeS003G014082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P07AtanRatio q11EdgeS003G014082P07AtanDown q11EdgeS003G014082P07AtanUp q11EdgeS003G014082P07AtanH0 q11EdgeS003G014082P07AtanP6 q11EdgeS003G014082P07AtanSeries
    q11EdgeS003G014082P07AtanDown_exact q11EdgeS003G014082P07AtanUp_exact q11EdgeS003G014082P07AtanH0_exact q11EdgeS003G014082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P07AtanDown = N3.frac (-36426937349) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P07AtanUp = N3.frac (-9106734337) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G014082P07AtanH0 = N3.frac (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd562181f8588ceb
  have hBridge7 : q11EdgeS003G014082P07AtanP6 = N3.frac (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_302cb50664035117
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-36426937349 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36426937348 rfl
  have hBridge11 : q11EdgeS003G014082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-36426937349 : Int) * (813111307225023744189783062078122163768856457212191617462935669692225392883809527300591681997785850748637888155405728735223 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-29619154646049430974638630368221133803176451884242603248305331969496052498965440087427958290763876341939297098924633656313657230543827 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanH0) = N3.frac (-29619154646049430974638630368221133803176451884242603248305331969496052498965440087427958290763876341939297098924633656313657230543827) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P07AtanDown) = N3.frac (36426937349) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36426937349) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36426937349 : Int) * (5458482289913145799179993621432534619855901299633292100140730833424093766315611045483918996448016942247221566886303720539486801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) = N3.frac (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) / (13 : Rat)) = N3.frac (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-29619154646049430974638630368221133803176451884242603248305331969496052498965440087427958290763876341939297098924633656313657230543827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanH0) - (((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) / (13 : Rat))) = N3.frac (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-29619154646049430974638630368221133803176451884242603248305331969496052498965440087427958290763876341939297098924633656313657230543827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (198835792395292216678232163222142562227764448049669608006443036152212018772680210114495106670602866690530091286288998634277490180639430549 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-465495690487980880341600876773432897471381918078845894716610004604115611013366165330791715773572786566948322962879242259598001120302294388323690780288981859241 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanH0) + (((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) / (13 : Rat))) = N3.frac (-465495690487980880341600876773432897471381918078845894716610004604115611013366165330791715773572786566948322962879242259598001120302294388323690780288981859241) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9106734337 : Int) * 1099511627776 - (-36426937349 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082P07AtanUp - q11EdgeS003G014082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-465495690487980880341600876773432897471381918078845894716610004604115611013366165330791715773572786566948322962879242259598001120302294388323690780288981859241 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanH0) + (((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P07AtanUp - q11EdgeS003G014082P07AtanDown)) = N3.frac (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P07AtanSeries.lo = N3.frac (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77069d975ec935b3
  have hBridge53 : q11EdgeS003G014082P07AtanSeries.hi = N3.frac (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f95f56a952695f8a
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanH0) - (((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) / (13 : Rat))) = q11EdgeS003G014082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P07AtanDown * q11EdgeS003G014082P07AtanH0) + (((-q11EdgeS003G014082P07AtanDown) * q11EdgeS003G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P07AtanUp - q11EdgeS003G014082P07AtanDown)) = q11EdgeS003G014082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_037b92fb493c6798 : q11EdgeS003G014082P07AtanShifted.lo = N3.frac (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5e73ebf9f4c4681 : q11EdgeS003G014082P07AtanShifted.hi = N3.frac (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanShifted_exact : atanS q11EdgeS003G014082P07AtanReduced = q11EdgeS003G014082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P07AtanReduced q11EdgeS003G014082P07AtanRatio q11EdgeS003G014082P07AtanIndex q11EdgeS003G014082P07AtanSeries q11EdgeS003G014082P07AtanShifted
    q11EdgeS003G014082P07AtanIndex_exact q11EdgeS003G014082P07AtanRatio_exact q11EdgeS003G014082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P07AtanSeries.lo = N3.frac (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77069d975ec935b3
  have hBridge9 : q11EdgeS003G014082P07AtanSeries.hi = N3.frac (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f95f56a952695f8a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-465495690487980880466867425982466993978668180908795708920101606875407464057425278106685287600361318939080240165359048274631958630664363527918509594091823105111 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P07AtanSeries.lo) = N3.frac (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-465495690475197320028056888585925256815378902056805385322396947741347363263700268060324775559180133074903323340979750976655840999545434927917005251959723588521 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P07AtanSeries.hi) = N3.frac (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P07AtanShifted.lo = N3.frac (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_037b92fb493c6798
  have hBridge21 : q11EdgeS003G014082P07AtanShifted.hi = N3.frac (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e73ebf9f4c4681
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P07AtanSeries.lo) = q11EdgeS003G014082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P07AtanSeries.hi) = q11EdgeS003G014082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87c148902e6e0c53 : q11EdgeS003G014082P07AtanPositive.lo = N3.frac (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c51d7774dddbe54f : q11EdgeS003G014082P07AtanPositive.hi = N3.frac (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P07AtanPositive_exact : atanP q11EdgeS003G014082P07AtanMagnitude = q11EdgeS003G014082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P07AtanMagnitude q11EdgeS003G014082P07AtanReduced q11EdgeS003G014082P07AtanShifted q11EdgeS003G014082P07AtanPositive
    q11EdgeS003G014082P07AtanReduced_exact q11EdgeS003G014082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P07AtanMagnitude = N3.frac (31586055988636899083) (6793794811250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6793794811250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6793794811249999999 rfl
  have hInt7 : (1 : Int) * 6793794811250000000 < (31586055988636899083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24792261177386899082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P07AtanShifted.lo = N3.frac (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_037b92fb493c6798
  have hBridge24 : q11EdgeS003G014082P07AtanShifted.hi = N3.frac (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5e73ebf9f4c4681
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (283989366688010174315367476697843000213625437572784867493619317580125294979592253653558226852634347141626984953716423525593510465051160494919919059696095763176017577505230503 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P07AtanShifted.hi) = N3.frac (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (283989366686791038986414507736625445744884958806893923125025815851290481246949570823536815779217199753395822066821438927375723101401120563273236426964568513553435080304062809 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P07AtanShifted.lo) = N3.frac (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P07AtanPositive.lo = N3.frac (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87c148902e6e0c53
  have hBridge46 : q11EdgeS003G014082P07AtanPositive.hi = N3.frac (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51d7774dddbe54f
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P07AtanShifted.hi) = q11EdgeS003G014082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P07AtanShifted.lo) = q11EdgeS003G014082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P07AtanValue_exact : atanI q11EdgeS003G014082P07AtanArgument = q11EdgeS003G014082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P07AtanArgument q11EdgeS003G014082P07AtanMagnitude q11EdgeS003G014082P07AtanPositive q11EdgeS003G014082P07AtanValue
    q11EdgeS003G014082P07AtanMagnitude_exact q11EdgeS003G014082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P07AtanArgument = N3.frac (31586055988636899083) (6793794811250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6793794811250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6793794811249999999 rfl
  have hInt7 : (0 : Int) * 6793794811250000000 ≤ (31586055988636899083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31586055988636899083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P07AtanPositive.lo = N3.frac (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87c148902e6e0c53
  have hBridge10 : q11EdgeS003G014082P07AtanPositive.hi = N3.frac (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51d7774dddbe54f
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1494165556181 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 923172385987021415600273354275856539747897434156421178573681605661040677982422740246766870512652457355302169514889568740030818524173595675501831813211863570268836105899999232 rfl
  have hInt13 : (1821589994990216819318538762199011404961777545511935728677997257571930809946289714765405950210991775720798181046088403238972781849469939087544060211087080977140793307235316057 : Int) * 1099511627776 < ((1494165556181 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 417281067946448680170127826575045313084817483698213852719726209574326111645291489977932232294805294997985927635346280338243648031366472779836200234637608429731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P07AtanPositive.lo) = N3.frac (1494165556181) 1099511627776 := root129_rdn_cert (1494165556181 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1494165556183 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 923172409439080239587944977259403478891136670740451644585849438440426180905426477427284066792336279979491190333112904043362636232692464644174166082984302583028829858494939135 rfl
  have hInt17 : (1821589994991435954654193998429896309909370030182081182310754333890038798835399436671604195232547494260152839447020676598957009698871158264582115176596308569040065964675731111 : Int) * 1099511627776 ≤ (1494165556183 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 417281044494389856182456203591498373941578247114183386707558376794940608722287752797415036015121472373796906817122945034911830322847603811163865964865169416971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G014082P07AtanPositive.hi) = N3.frac (1494165556183) 1099511627776 := root129_rup_cert (1494165556183 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P07AtanValue.lo = N3.frac (1494165556181) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082P07AtanValue.hi = N3.frac (1494165556183) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1494165556181 : Int) * 1099511627776 = (1494165556181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P07AtanPositive.lo) = q11EdgeS003G014082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1494165556183 : Int) * 1099511627776 = (1494165556183 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P07AtanPositive.hi) = q11EdgeS003G014082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P07 : EV := ⟨⟨((-637322800435 : Rat) / 1099511627776), ((-39832675027 : Rat) / 68719476736)⟩, ⟨((266596665601 : Rat) / 1099511627776), ((533193331205 : Rat) / 2199023255552)⟩, ⟨((1494165556181 : Rat) / 1099511627776), ((1494165556183 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082P07AtU_exact : edge q11EdgeS003G014082P07U q11EdgeS003G014082Y = q11EdgeS003G014082P07 := by
  refine q11Edge082_exact q11EdgeS003G014082P07U q11EdgeS003G014082Y q11EdgeS003G014082P07LogArgument q11EdgeS003G014082P07AtanArgument q11EdgeS003G014082P07LogValue q11EdgeS003G014082P07AtanValue q11EdgeS003G014082P07
    q11EdgeS003G014082P07LogArgument_exact q11EdgeS003G014082P07AtanArgument_exact q11EdgeS003G014082P07LogValue_exact q11EdgeS003G014082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P07U = N3.frac (31586055988636899083) (25352057725347475625) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (25352057725347475625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25352057725347475624 rfl
  have hInt18 : (0 : Int) * 25352057725347475625 ≤ (31586055988636899083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31586055988636899083 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P07LogValue.lo = N3.frac (266596665601) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G014082P07LogValue.hi = N3.frac (533193331205) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (266596665601 : Int) * (1099511627776 : Int) = (266596665601 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) = N3.frac (266596665601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (533193331205 : Int) * (2199023255552 : Int) = (533193331205 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) = N3.frac (533193331205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P07AtanValue.lo = N3.frac (1494165556181) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082P07AtanValue.hi = N3.frac (1494165556183) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((266596665601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-832914962175 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) - (1 : Rat)) = N3.frac (-832914962175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1114995290282716754386249318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31586055988636899083 : Int) * (-832914962175 : Int) * (1114995290282716754386249318400 : Int) = (-1052339945161317401181049487421 : Int) * 25352057725347475625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1052339945161317401181049487421) (1114995290282716754386249318400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1494165556181 : Int) * (348436028213348985745702912 : Int) = (126888177534136852072953125 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.lo) = N3.frac (126888177534136852072953125) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1114995290282716754386249318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1114995290282716754386249318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1052339945161317401181049487421 : Int) * 348436028213348985745702912 + (126888177534136852072953125 : Int) * 1114995290282716754386249318400) * (1114995290282716754386249318400 : Int) = (-646297777052079474547599487421 : Int) * 1114995290282716754386249318400 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.lo)) = N3.frac (-646297777052079474547599487421) (1114995290282716754386249318400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((533193331205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1665829924347 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1665829924347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25352057725347475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55749764514135837719312465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31586055988636899083 : Int) * (-1665829924347 : Int) * (55749764514135837719312465920000 : Int) = (-52616997257971111891086563673801 : Int) * 25352057725347475625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52616997257971111891086563673801) (55749764514135837719312465920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1494165556183 : Int) * (348436028213348985745702912 : Int) = (126888177534306696943234375 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.hi) = N3.frac (126888177534306696943234375) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55749764514135837719312465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55749764514135837719312465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52616997257971111891086563673801 : Int) * 348436028213348985745702912 + (126888177534306696943234375 : Int) * 55749764514135837719312465920000) * (55749764514135837719312465920000 : Int) = (-32314888852482040380169063673801 : Int) * 55749764514135837719312465920000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.hi)) = N3.frac (-32314888852482040380169063673801) (55749764514135837719312465920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1114995290282716754386249318400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-637322800435 : Int) * 1114995290282716754386249318400 ≤ (-646297777052079474547599487421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274542999788611651231027298304 rfl
  have hInt80 : (-646297777052079474547599487421 : Int) * 1099511627776 < ((-637322800435 : Int)+1) * 1114995290282716754386249318400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840452290494105103155222020095 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.lo))) = N3.frac (-637322800435) 1099511627776 := root129_rdn_cert (-637322800435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55749764514135837719312465920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-637322800432 : Int)-1) * 55749764514135837719312465920000 < (-32314888852482040380169063673801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36294754033203517442545548263423 rfl
  have hInt84 : (-32314888852482040380169063673801 : Int) * 1099511627776 ≤ (-637322800432 : Int) * 55749764514135837719312465920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19455010480932320276766917656576 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.hi))) = N3.frac (-637322800432) 1099511627776 := root129_rup_cert (-637322800432 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P07.g.lo = N3.frac (-637322800435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-637322800435 : Int) * 1099511627776 = (-637322800435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.lo))) = q11EdgeS003G014082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P07.g.hi = N3.frac (-39832675027) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-637322800432 : Int) * 68719476736 = (-39832675027 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P07AtanValue.hi))) = q11EdgeS003G014082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P07.l.lo = N3.frac (266596665601) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (266596665601 : Int) * 1099511627776 = (266596665601 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.lo) = q11EdgeS003G014082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P07.l.hi = N3.frac (533193331205) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (533193331205 : Int) * 2199023255552 = (533193331205 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P07LogValue.hi) = q11EdgeS003G014082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P07.a.lo = N3.frac (1494165556181) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1494165556181 : Int) * 1099511627776 = (1494165556181 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082P07AtanValue.lo = q11EdgeS003G014082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P07.a.hi = N3.frac (1494165556183) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1494165556183 : Int) * 1099511627776 = (1494165556183 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082P07AtanValue.hi = q11EdgeS003G014082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P07_exact : edge (q11EdgeS003G014082X - pinnedEdge 7) q11EdgeS003G014082Y = q11EdgeS003G014082P07 := by
  rw [q11EdgeS003G014082P07U_exact]
  exact q11EdgeS003G014082P07AtU_exact

end Li2Lean.P0.Q11Data
end
