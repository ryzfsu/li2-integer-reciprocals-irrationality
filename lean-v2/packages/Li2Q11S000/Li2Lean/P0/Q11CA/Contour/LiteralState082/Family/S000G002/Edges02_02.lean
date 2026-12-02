/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P02U : Rat := ((2382997011744291636629 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082P02LogArgument : Rat := ((5678704884696619621953005272193875374483641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082P02AtanArgument : Rat := ((2382997011744291636629 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082P02U_exact : q11EdgeS000G002082X - pinnedEdge 2 = q11EdgeS000G002082P02U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (16 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (2382997011744291636629 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 2) = N3.frac (2382997011744291636629) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P02U = N3.frac (2382997011744291636629) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382997011744291636629 : Int) * 1250004595902350605000 = (2382997011744291636629 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 2) = q11EdgeS000G002082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P02LogArgument_exact : q11EdgeS000G002082P02U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P02LogArgument := by
  have hBridge1 : q11EdgeS000G002082P02U = N3.frac (2382997011744291636629) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382997011744291636629 : Int) * (2382997011744291636629 : Int) * (1562511489776998830916296564343866025000000 : Int) = (5678674757982223612352380272193875374483641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082P02U * q11EdgeS000G002082P02U) = N3.frac (5678674757982223612352380272193875374483641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02U ^ 2) = (q11EdgeS000G002082P02U * q11EdgeS000G002082P02U) := pow_two q11EdgeS000G002082P02U
  have hBridge8 : (q11EdgeS000G002082P02U ^ 2) = N3.frac (5678674757982223612352380272193875374483641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5678674757982223612352380272193875374483641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (5678704884696619621953005272193875374483641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P02U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (5678704884696619621953005272193875374483641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P02LogArgument = N3.frac (5678704884696619621953005272193875374483641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5678704884696619621953005272193875374483641 : Int) * 1562511489776998830916296564343866025000000 = (5678704884696619621953005272193875374483641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P02U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P02AtanArgument_exact : q11EdgeS000G002082P02U / q11EdgeS000G002082Y = q11EdgeS000G002082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P02U = N3.frac (2382997011744291636629) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382997011744291636629 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (2382997011744291636629 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P02U / q11EdgeS000G002082Y) = N3.frac (2382997011744291636629) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P02AtanArgument = N3.frac (2382997011744291636629) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382997011744291636629 : Int) * 5488780775000000000 = (2382997011744291636629 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P02U / q11EdgeS000G002082Y) = q11EdgeS000G002082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P02LogK : Int := 2
def q11EdgeS000G002082P02LogDown : Rat := ((499500491059 : Rat) / 549755813888)
def q11EdgeS000G002082P02LogUp : Rat := ((999000982119 : Rat) / 1099511627776)
def q11EdgeS000G002082P02LogY : Rat := ((-50255322829 : Rat) / 1049256304947)
theorem q11EdgeS000G002082P02LogK_exact : logRed q11EdgeS000G002082P02LogArgument = q11EdgeS000G002082P02LogK := by
  have hBridge1 : q11EdgeS000G002082P02LogArgument = N3.frac (5678704884696619621953005272193875374483641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-453496812706845496053231721005667380618039 : Int) * 5678704884696619621953005272193875374483641 + (1648163602227497198778080716935450445967323 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P02LogArgument.num = (5678704884696619621953005272193875374483641 : Int) ∧ q11EdgeS000G002082P02LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-453496812706845496053231721005667380618039) (1648163602227497198778080716935450445967323) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5678704884696619621953005272193875374483641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5678704884696619621953005272193875374483641 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5678704884696619621953005272193875374483641 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5678704884696619621953005272193875374483641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (5678704884696619621953005272193875374483641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P02LogArgument / pow2z (2 : Int)) = N3.frac (5678704884696619621953005272193875374483641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250045959107995323665186257375464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250045959107995323665186257375464099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5678704884696619621953005272193875374483641 : Int) * 3 ≤ (4 : Int) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7964069182342122428801729212920230276549077 rfl
  have hBridge42 : (q11EdgeS000G002082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250045959107995323665186257375464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250045959107995323665186257375464099999999 rfl
  have hInt45 : (2 : Int) * 6250045959107995323665186257375464100000000 ≤ (5678704884696619621953005272193875374483641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4536022735873868218528643301830697923450923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5678704884696619621953005272193875374483641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G002082P02LogDown_exact : rdn (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK) = q11EdgeS000G002082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogArgument = N3.frac (5678704884696619621953005272193875374483641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5678704884696619621953005272193875374483641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (5678704884696619621953005272193875374483641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK) = N3.frac (5678704884696619621953005272193875374483641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250045959107995323665186257375464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (999000982118 : Int) * 6250045959107995323665186257375464100000000 ≤ (5678704884696619621953005272193875374483641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778036890578212481512506680138727593212416 rfl
  have hInt18 : (5678704884696619621953005272193875374483641 : Int) * 1099511627776 < ((999000982118 : Int)+1) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5472009068529782842152679577236736506787583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK)) = N3.frac (999000982118) 1099511627776 := root129_rdn_cert (999000982118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P02LogDown = N3.frac (499500491059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (999000982118 : Int) * 549755813888 = (499500491059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK)) = q11EdgeS000G002082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P02LogUp_exact : rup (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK) = q11EdgeS000G002082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogArgument = N3.frac (5678704884696619621953005272193875374483641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250045959107995323665186257375464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5678704884696619621953005272193875374483641 : Int) * 1 * (6250045959107995323665186257375464100000000 : Int) = (5678704884696619621953005272193875374483641 : Int) * 1562511489776998830916296564343866025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK) = N3.frac (5678704884696619621953005272193875374483641) (6250045959107995323665186257375464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250045959107995323665186257375464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((999000982119 : Int)-1) * 6250045959107995323665186257375464100000000 < (5678704884696619621953005272193875374483641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778036890578212481512506680138727593212415 rfl
  have hInt18 : (5678704884696619621953005272193875374483641 : Int) * 1099511627776 ≤ (999000982119 : Int) * 6250045959107995323665186257375464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5472009068529782842152679577236736506787584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK)) = N3.frac (999000982119) 1099511627776 := root129_rup_cert (999000982119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P02LogUp = N3.frac (999000982119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (999000982119 : Int) * 1099511627776 = (999000982119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P02LogArgument / pow2z q11EdgeS000G002082P02LogK)) = q11EdgeS000G002082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P02LogY_exact : logCoordinate q11EdgeS000G002082P02LogDown = q11EdgeS000G002082P02LogY := by
  have hBridge1 : q11EdgeS000G002082P02LogDown = N3.frac (499500491059) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499500491059 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50255322829 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P02LogDown - (1 : Rat)) = N3.frac (-50255322829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499500491059 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049256304947 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P02LogDown + (1 : Rat)) = N3.frac (1049256304947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50255322829 : Int) * 549755813888 * (1049256304947 : Int) = (-50255322829 : Int) * 549755813888 * (1049256304947 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P02LogDown - (1 : Rat)) / (q11EdgeS000G002082P02LogDown + (1 : Rat))) = N3.frac (-50255322829) (1049256304947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P02LogDown = ((q11EdgeS000G002082P02LogDown - (1 : Rat)) / (q11EdgeS000G002082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P02LogDown = N3.frac (-50255322829) (1049256304947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt23 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50255322829 : Int) * 1049256304947 = (-50255322829 : Int) * 1049256304947 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P02LogDown = q11EdgeS000G002082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P02LogH0 : Rat := ((623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308 : Rat) / 622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865)
def q11EdgeS000G002082P02LogH1 : Rat := ((188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923 : Rat) / 565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985)
def q11EdgeS000G002082P02LogH2 : Rat := ((102918292671111761672929417930081378667978104858669374410104408196779719008 : Rat) / 513748130867792439011641326752515148237806277554885830965733377257580884665)
def q11EdgeS000G002082P02LogH3 : Rat := ((13356562110944718295548323897787618878316883787815 : Rat) / 93329099476647752927570413572497491395395356187037)
def q11EdgeS000G002082P02LogH4 : Rat := ((1348117456159463722274452 : Rat) / 12110326728181350423400899)
def q11EdgeS000G002082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P02LogP1 : Rat := ((2525597472647008563241 : Rat) / 1100938793471031856672809)
def q11EdgeS000G002082P02LogP2 : Rat := ((6378642593840957167786263534411183096424081 : Rat) / 1212066226969451336721693682759707680459679950481)
def q11EdgeS000G002082P02LogP3 : Rat := ((16109883613923280573090150231624279974832961351663562212643806521 : Rat) / 1334410729526733607822445004551987398020276045597106054456450330539171129)
def q11EdgeS000G002082P02LogP4 : Rat := ((40687081339962094068367425159886881147190419560282997681877046918309403093249396694561 : Rat) / 1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361)
def q11EdgeS000G002082P02LogP5 : Rat := ((102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201 : Rat) / 1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049)
def q11EdgeS000G002082P02LogP6 : Rat := ((259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441 : Rat) / 1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641)
theorem q11EdgeS000G002082P02LogH6_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 6 0 = q11EdgeS000G002082P02LogH6 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P02LogH5_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 5 1 = q11EdgeS000G002082P02LogH5 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2525597472647008563241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100938793471031856672809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH6)) = q11EdgeS000G002082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 5 0 q11EdgeS000G002082P02LogH6 q11EdgeS000G002082P02LogH5 q11EdgeS000G002082P02LogH6_exact hBridge32
theorem q11EdgeS000G002082P02LogH4_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 4 2 = q11EdgeS000G002082P02LogH4 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH4 = N3.frac (1348117456159463722274452) (12110326728181350423400899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12110326728181350423400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2525597472647008563241 : Int) * (1 : Int) * (12110326728181350423400899 : Int) = (2525597472647008563241 : Int) * 1100938793471031856672809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH5) = N3.frac (2525597472647008563241) (12110326728181350423400899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12110326728181350423400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12110326728181350423400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12110326728181350423400899 + (2525597472647008563241 : Int) * 9) * (12110326728181350423400899 : Int) = (1348117456159463722274452 : Int) * 9 * 12110326728181350423400899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH5)) = N3.frac (1348117456159463722274452) (12110326728181350423400899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12110326728181350423400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12110326728181350423400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1348117456159463722274452 : Int) * 12110326728181350423400899 = (1348117456159463722274452 : Int) * 12110326728181350423400899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH5)) = q11EdgeS000G002082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 4 1 q11EdgeS000G002082P02LogH5 q11EdgeS000G002082P02LogH4 q11EdgeS000G002082P02LogH5_exact hBridge32
theorem q11EdgeS000G002082P02LogH3_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 3 3 = q11EdgeS000G002082P02LogH3 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH3 = N3.frac (13356562110944718295548323897787618878316883787815) (93329099476647752927570413572497491395395356187037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P02LogH4 = N3.frac (1348117456159463722274452) (12110326728181350423400899) := rfl
  have hInt19 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12110326728181350423400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13332728496663964703938630510356784485056479455291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2525597472647008563241 : Int) * (1348117456159463722274452 : Int) * (13332728496663964703938630510356784485056479455291 : Int) = (3404802040107655944241912490119199037200618932 : Int) * 1100938793471031856672809 * 12110326728181350423400899 := rfl
  have hBridge23 : ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH4) = N3.frac (3404802040107655944241912490119199037200618932) (13332728496663964703938630510356784485056479455291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13332728496663964703938630510356784485056479455291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93329099476647752927570413572497491395395356187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13332728496663964703938630510356784485056479455291 + (3404802040107655944241912490119199037200618932 : Int) * 7) * (93329099476647752927570413572497491395395356187037 : Int) = (13356562110944718295548323897787618878316883787815 : Int) * 7 * 13332728496663964703938630510356784485056479455291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH4)) = N3.frac (13356562110944718295548323897787618878316883787815) (93329099476647752927570413572497491395395356187037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93329099476647752927570413572497491395395356187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93329099476647752927570413572497491395395356187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13356562110944718295548323897787618878316883787815 : Int) * 93329099476647752927570413572497491395395356187037 = (13356562110944718295548323897787618878316883787815 : Int) * 93329099476647752927570413572497491395395356187037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH4)) = q11EdgeS000G002082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 3 2 q11EdgeS000G002082P02LogH4 q11EdgeS000G002082P02LogH3 q11EdgeS000G002082P02LogH4_exact hBridge32
theorem q11EdgeS000G002082P02LogH2_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 2 4 = q11EdgeS000G002082P02LogH2 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH2 = N3.frac (102918292671111761672929417930081378667978104858669374410104408196779719008) (513748130867792439011641326752515148237806277554885830965733377257580884665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P02LogH3 = N3.frac (13356562110944718295548323897787618878316883787815) (93329099476647752927570413572497491395395356187037) := rfl
  have hInt19 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93329099476647752927570413572497491395395356187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102749626173558487802328265350503029647561255510977166193146675451516176933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2525597472647008563241 : Int) * (13356562110944718295548323897787618878316883787815 : Int) * (102749626173558487802328265350503029647561255510977166193146675451516176933 : Int) = (33733299510654774120230515915669804083369869538441643391546549052708415 : Int) * 1100938793471031856672809 * 93329099476647752927570413572497491395395356187037 := rfl
  have hBridge23 : ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH3) = N3.frac (33733299510654774120230515915669804083369869538441643391546549052708415) (102749626173558487802328265350503029647561255510977166193146675451516176933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102749626173558487802328265350503029647561255510977166193146675451516176933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (513748130867792439011641326752515148237806277554885830965733377257580884665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102749626173558487802328265350503029647561255510977166193146675451516176933 + (33733299510654774120230515915669804083369869538441643391546549052708415 : Int) * 5) * (513748130867792439011641326752515148237806277554885830965733377257580884665 : Int) = (102918292671111761672929417930081378667978104858669374410104408196779719008 : Int) * 5 * 102749626173558487802328265350503029647561255510977166193146675451516176933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH3)) = N3.frac (102918292671111761672929417930081378667978104858669374410104408196779719008) (513748130867792439011641326752515148237806277554885830965733377257580884665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513748130867792439011641326752515148237806277554885830965733377257580884665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513748130867792439011641326752515148237806277554885830965733377257580884665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102918292671111761672929417930081378667978104858669374410104408196779719008 : Int) * 513748130867792439011641326752515148237806277554885830965733377257580884665 = (102918292671111761672929417930081378667978104858669374410104408196779719008 : Int) * 513748130867792439011641326752515148237806277554885830965733377257580884665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH3)) = q11EdgeS000G002082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 2 3 q11EdgeS000G002082P02LogH3 q11EdgeS000G002082P02LogH2 q11EdgeS000G002082P02LogH3_exact hBridge32
theorem q11EdgeS000G002082P02LogH1_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 1 5 = q11EdgeS000G002082P02LogH1 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH1 = N3.frac (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923) (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P02LogH2 = N3.frac (102918292671111761672929417930081378667978104858669374410104408196779719008) (513748130867792439011641326752515148237806277554885830965733377257580884665) := rfl
  have hInt19 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513748130867792439011641326752515148237806277554885830965733377257580884665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2525597472647008563241 : Int) * (102918292671111761672929417930081378667978104858669374410104408196779719008 : Int) * (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) = (259930179859305009382969789824783475976664605988583269293034897897972881927674177374333777784928 : Int) * 1100938793471031856672809 * 513748130867792439011641326752515148237806277554885830965733377257580884665 := rfl
  have hBridge23 : ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH2) = N3.frac (259930179859305009382969789824783475976664605988583269293034897897972881927674177374333777784928) (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 + (259930179859305009382969789824783475976664605988583269293034897897972881927674177374333777784928 : Int) * 3) * (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) = (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923 : Int) * 3 * 565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH2)) = N3.frac (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923) (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923 : Int) * 565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 = (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923 : Int) * 565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH2)) = q11EdgeS000G002082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 1 4 q11EdgeS000G002082P02LogH2 q11EdgeS000G002082P02LogH1 q11EdgeS000G002082P02LogH2_exact hBridge32
theorem q11EdgeS000G002082P02LogH0_exact : hsum (q11EdgeS000G002082P02LogY ^ 2) 0 6 = q11EdgeS000G002082P02LogH0 := by
  have hBridge1 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt2 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge6 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge8 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P02LogH0 = N3.frac (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308) (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P02LogH1 = N3.frac (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923) (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985) := rfl
  have hInt19 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2525597472647008563241 : Int) * (188795012628387700450997651314918590096199855450222244153318284011595171348583651290098542334642923 : Int) * (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) = (476820206742616041562692505158011745135097563138870402120627615894839958906307474077582733752767558316736387430998593443 : Int) * 1100938793471031856672809 * 565605247345585186324844044575281419860669572532700982652075747341091595399967931338172625670573985 := rfl
  have hBridge23 : ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH1) = N3.frac (476820206742616041562692505158011745135097563138870402120627615894839958906307474077582733752767558316736387430998593443) (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 + (476820206742616041562692505158011745135097563138870402120627615894839958906307474077582733752767558316736387430998593443 : Int) * 1) * (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) = (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308 : Int) * 1 * 622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH1)) = N3.frac (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308) (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308 : Int) * 622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 = (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308 : Int) * 622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P02LogY ^ 2) * q11EdgeS000G002082P02LogH1)) = q11EdgeS000G002082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 0 5 q11EdgeS000G002082P02LogH1 q11EdgeS000G002082P02LogH0 q11EdgeS000G002082P02LogH1_exact hBridge32
theorem q11EdgeS000G002082P02LogP0_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P02LogP0 := by
  have hBridge1 : q11EdgeS000G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P02LogP1_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P02LogP1 := by
  have hBridge1 : q11EdgeS000G002082P02LogP1 = N3.frac (2525597472647008563241) (1100938793471031856672809) := rfl
  have hBridge2 : q11EdgeS000G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt4 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge8 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge10 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2525597472647008563241 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1 * 1100938793471031856672809 := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogP0 * (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2525597472647008563241 : Int) * 1100938793471031856672809 = (2525597472647008563241 : Int) * 1100938793471031856672809 := rfl
  have hBridge19 : (q11EdgeS000G002082P02LogP0 * (q11EdgeS000G002082P02LogY ^ 2)) = q11EdgeS000G002082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 0 q11EdgeS000G002082P02LogP0 q11EdgeS000G002082P02LogP1 q11EdgeS000G002082P02LogP0_exact hBridge19
theorem q11EdgeS000G002082P02LogP2_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P02LogP2 := by
  have hBridge1 : q11EdgeS000G002082P02LogP2 = N3.frac (6378642593840957167786263534411183096424081) (1212066226969451336721693682759707680459679950481) := rfl
  have hBridge2 : q11EdgeS000G002082P02LogP1 = N3.frac (2525597472647008563241) (1100938793471031856672809) := rfl
  have hBridge3 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt4 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge8 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge10 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge9.trans hBridge8
  have hInt11 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1212066226969451336721693682759707680459679950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2525597472647008563241 : Int) * (2525597472647008563241 : Int) * (1212066226969451336721693682759707680459679950481 : Int) = (6378642593840957167786263534411183096424081 : Int) * 1100938793471031856672809 * 1100938793471031856672809 := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogP1 * (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (6378642593840957167786263534411183096424081) (1212066226969451336721693682759707680459679950481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1212066226969451336721693682759707680459679950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212066226969451336721693682759707680459679950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6378642593840957167786263534411183096424081 : Int) * 1212066226969451336721693682759707680459679950481 = (6378642593840957167786263534411183096424081 : Int) * 1212066226969451336721693682759707680459679950481 := rfl
  have hBridge19 : (q11EdgeS000G002082P02LogP1 * (q11EdgeS000G002082P02LogY ^ 2)) = q11EdgeS000G002082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 1 q11EdgeS000G002082P02LogP1 q11EdgeS000G002082P02LogP2 q11EdgeS000G002082P02LogP1_exact hBridge19
theorem q11EdgeS000G002082P02LogP3_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P02LogP3 := by
  have hBridge1 : q11EdgeS000G002082P02LogP3 = N3.frac (16109883613923280573090150231624279974832961351663562212643806521) (1334410729526733607822445004551987398020276045597106054456450330539171129) := rfl
  have hBridge2 : q11EdgeS000G002082P02LogP2 = N3.frac (6378642593840957167786263534411183096424081) (1212066226969451336721693682759707680459679950481) := rfl
  have hBridge3 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt4 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge8 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge10 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge9.trans hBridge8
  have hInt11 : (1212066226969451336721693682759707680459679950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334410729526733607822445004551987398020276045597106054456450330539171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6378642593840957167786263534411183096424081 : Int) * (2525597472647008563241 : Int) * (1334410729526733607822445004551987398020276045597106054456450330539171129 : Int) = (16109883613923280573090150231624279974832961351663562212643806521 : Int) * 1212066226969451336721693682759707680459679950481 * 1100938793471031856672809 := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogP2 * (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (16109883613923280573090150231624279974832961351663562212643806521) (1334410729526733607822445004551987398020276045597106054456450330539171129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334410729526733607822445004551987398020276045597106054456450330539171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334410729526733607822445004551987398020276045597106054456450330539171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16109883613923280573090150231624279974832961351663562212643806521 : Int) * 1334410729526733607822445004551987398020276045597106054456450330539171129 = (16109883613923280573090150231624279974832961351663562212643806521 : Int) * 1334410729526733607822445004551987398020276045597106054456450330539171129 := rfl
  have hBridge19 : (q11EdgeS000G002082P02LogP2 * (q11EdgeS000G002082P02LogY ^ 2)) = q11EdgeS000G002082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 2 q11EdgeS000G002082P02LogP2 q11EdgeS000G002082P02LogP3 q11EdgeS000G002082P02LogP2_exact hBridge19
theorem q11EdgeS000G002082P02LogP4_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P02LogP4 := by
  have hBridge1 : q11EdgeS000G002082P02LogP4 = N3.frac (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561) (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361) := rfl
  have hBridge2 : q11EdgeS000G002082P02LogP3 = N3.frac (16109883613923280573090150231624279974832961351663562212643806521) (1334410729526733607822445004551987398020276045597106054456450330539171129) := rfl
  have hBridge3 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt4 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge8 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge10 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge9.trans hBridge8
  have hInt11 : (1334410729526733607822445004551987398020276045597106054456450330539171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16109883613923280573090150231624279974832961351663562212643806521 : Int) * (2525597472647008563241 : Int) * (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 : Int) = (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561 : Int) * 1334410729526733607822445004551987398020276045597106054456450330539171129 * 1100938793471031856672809 := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogP3 * (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561) (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561 : Int) * 1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 = (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561 : Int) * 1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 := rfl
  have hBridge19 : (q11EdgeS000G002082P02LogP3 * (q11EdgeS000G002082P02LogY ^ 2)) = q11EdgeS000G002082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 3 q11EdgeS000G002082P02LogP3 q11EdgeS000G002082P02LogP4 q11EdgeS000G002082P02LogP3_exact hBridge19
theorem q11EdgeS000G002082P02LogP5_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P02LogP5 := by
  have hBridge1 : q11EdgeS000G002082P02LogP5 = N3.frac (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201) (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049) := rfl
  have hBridge2 : q11EdgeS000G002082P02LogP4 = N3.frac (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561) (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361) := rfl
  have hBridge3 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt4 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge8 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge10 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge9.trans hBridge8
  have hInt11 : (1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40687081339962094068367425159886881147190419560282997681877046918309403093249396694561 : Int) * (2525597472647008563241 : Int) * (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 : Int) = (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201 : Int) * 1469104538559961522921672843052679012625115772812210344550846096989848299740176445034214612131361 * 1100938793471031856672809 := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogP4 * (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201) (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201 : Int) * 1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 = (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201 : Int) * 1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 := rfl
  have hBridge19 : (q11EdgeS000G002082P02LogP4 * (q11EdgeS000G002082P02LogY ^ 2)) = q11EdgeS000G002082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 4 q11EdgeS000G002082P02LogP4 q11EdgeS000G002082P02LogP5 q11EdgeS000G002082P02LogP4_exact hBridge19
theorem q11EdgeS000G002082P02LogP6_exact : (q11EdgeS000G002082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P02LogP6 := by
  have hBridge1 : q11EdgeS000G002082P02LogP6 = N3.frac (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441) (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641) := rfl
  have hBridge2 : q11EdgeS000G002082P02LogP5 = N3.frac (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201) (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049) := rfl
  have hBridge3 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hInt4 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge8 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge10 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge9.trans hBridge8
  have hInt11 : (1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102759189801591527395133539711535599010493589221198293753469215229219420676770970149372031051229967129232201 : Int) * (2525597472647008563241 : Int) * (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 : Int) = (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441 : Int) * 1617394178165021035616177332285666121739234605355622700879823925194959473511446538457701552154700202848852986609504863049 * 1100938793471031856672809 := rfl
  have hBridge15 : (q11EdgeS000G002082P02LogP5 * (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441) (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441 : Int) * 1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 = (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441 : Int) * 1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 := rfl
  have hBridge19 : (q11EdgeS000G002082P02LogP5 * (q11EdgeS000G002082P02LogY ^ 2)) = q11EdgeS000G002082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02LogY ^ 2) 5 q11EdgeS000G002082P02LogP5 q11EdgeS000G002082P02LogP6 q11EdgeS000G002082P02LogP5_exact hBridge19
def q11EdgeS000G002082P02LogPositive : QI := ⟨((1418841401607 : Rat) / 1099511627776), ((1418841401609 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P02LogPositive_exact : logPos q11EdgeS000G002082P02LogArgument q11EdgeS000G002082P02LogK = q11EdgeS000G002082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P02LogArgument q11EdgeS000G002082P02LogK q11EdgeS000G002082P02LogDown q11EdgeS000G002082P02LogUp q11EdgeS000G002082P02LogY q11EdgeS000G002082P02LogH0 q11EdgeS000G002082P02LogP6 q11EdgeS000G002082P02LogPositive
    q11EdgeS000G002082P02LogDown_exact q11EdgeS000G002082P02LogUp_exact q11EdgeS000G002082P02LogY_exact q11EdgeS000G002082P02LogH0_exact q11EdgeS000G002082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02LogDown = N3.frac (499500491059) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P02LogUp = N3.frac (999000982119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P02LogY = N3.frac (-50255322829) (1049256304947) := rfl
  have hBridge7 : q11EdgeS000G002082P02LogH0 = N3.frac (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308) (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865) := rfl
  have hBridge8 : q11EdgeS000G002082P02LogP6 = N3.frac (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441) (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499500491059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499500491058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049256304947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049256304946 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50255322829 : Int) * 1 < (0 : Int) * 1049256304947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50255322828 rfl
  have hBridge16 : q11EdgeS000G002082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082P02LogY) = N3.frac (50255322829) (1049256304947) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50255322829) (1049256304947))
  have hInt18 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50255322829 : Int) * (623173578800275714753790965435139468614740420625053610240852838815954237260813224780292680313312345655125136232090370867308 : Int) * (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) = (-31317789381111126559160483219526514455873293266547319148085999858976882309232629282406151246251204797209549219736306257438900262174332 : Int) * 1049256304947 * 622696758593533098712228272929981456869605323061914739838732211200059397301906917306215097579559578096808399844659372273865 := rfl
  have hBridge22 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0) = N3.frac (-31317789381111126559160483219526514455873293266547319148085999858976882309232629282406151246251204797209549219736306257438900262174332) (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31317789381111126559160483219526514455873293266547319148085999858976882309232629282406151246251204797209549219736306257438900262174332 : Int) * (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) = (-62635578762222253118320966439053028911746586533094638296171999717953764618465258564812302492502409594419098439472612514877800524348664 : Int) * 1 * 653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) = N3.frac (-62635578762222253118320966439053028911746586533094638296171999717953764618465258564812302492502409594419098439472612514877800524348664) (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1868360332750020213139083826946208576923409839064505044917069829421379233708476730314591714075549558853315026323376487807389293602036442421745456496763369027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50255322829 : Int) * (259528350054153818919104966992949960922999575918868617958723993394533251399338345186253417270054804441078284044764055740482123441 : Int) * (1868360332750020213139083826946208576923409839064505044917069829421379233708476730314591714075549558853315026323376487807389293602036442421745456496763369027 : Int) = (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * 1049256304947 * 1780651995076069396483746175782900941672114697440990953951372586682528422645647801673025017051691564299968327787436844785148511807750646347134641 := rfl
  have hBridge32 : ((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) = N3.frac (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589) (1868360332750020213139083826946208576923409839064505044917069829421379233708476730314591714075549558853315026323376487807389293602036442421745456496763369027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049256304947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50255322829 : Int) * (-50255322829 : Int) * (1100938793471031856672809 : Int) = (2525597472647008563241 : Int) * 1049256304947 * 1049256304947 := rfl
  have hBridge37 : (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) = N3.frac (2525597472647008563241) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082P02LogY ^ 2) = (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogY) := pow_two q11EdgeS000G002082P02LogY
  have hBridge39 : (q11EdgeS000G002082P02LogY ^ 2) = N3.frac (2525597472647008563241) (1100938793471031856672809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100938793471031856672809 - (2525597472647008563241 : Int) * 1) * (1100938793471031856672809 : Int) = (1098413195998384848109568 : Int) * 1 * 1100938793471031856672809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2)) = N3.frac (1098413195998384848109568) (1100938793471031856672809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1868360332750020213139083826946208576923409839064505044917069829421379233708476730314591714075549558853315026323376487807389293602036442421745456496763369027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100938793471031856672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1864074239678932937340259888962147390326231013258919068224105409486749472797555437910902336728156616439802042104422846839887911482404332422920399941118459904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098413195998384848109568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * 1100938793471031856672809 * (1864074239678932937340259888962147390326231013258919068224105409486749472797555437910902336728156616439802042104422846839887911482404332422920399941118459904 : Int) = (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * 1868360332750020213139083826946208576923409839064505044917069829421379233708476730314591714075549558853315026323376487807389293602036442421745456496763369027 * (1098413195998384848109568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))) = N3.frac (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589) (1864074239678932937340259888962147390326231013258919068224105409486749472797555437910902336728156616439802042104422846839887911482404332422920399941118459904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1864074239678932937340259888962147390326231013258919068224105409486749472797555437910902336728156616439802042104422846839887911482404332422920399941118459904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * (932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 : Int) = (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * 1 * 1864074239678932937340259888962147390326231013258919068224105409486749472797555437910902336728156616439802042104422846839887911482404332422920399941118459904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2)))) = N3.frac (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589) (932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G002082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G002082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((999000982119 : Int) * 549755813888 - (499500491059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G002082P02LogUp - q11EdgeS000G002082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (999000982118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499500491059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (999000982118 : Int) = (1 : Int) * 1099511627776 * (499500491059 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082P02LogUp - q11EdgeS000G002082P02LogDown) / q11EdgeS000G002082P02LogDown) = N3.frac (1) (999000982118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (358834291138194590438000028625213372637799470052341920633140291326199273513529421797848699820170148664661893105101398016678422960362833991412176988665303531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62635578762222253118320966439053028911746586533094638296171999717953764618465258564812302492502409594419098439472612514877800524348664 : Int) * 932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 - (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * 653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155) * (358834291138194590438000028625213372637799470052341920633140291326199273513529421797848699820170148664661893105101398016678422960362833991412176988665303531520 : Int) = (-34399873125710556589717087469639414940345857672188685678103436999608866414778727946581647948435778463884857789741999450755609875510239294376592715137537025341 : Int) * 653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 * 932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) = N3.frac (-34399873125710556589717087469639414940345857672188685678103436999608866414778727946581647948435778463884857789741999450755609875510239294376592715137537025341) (358834291138194590438000028625213372637799470052341920633140291326199273513529421797848699820170148664661893105101398016678422960362833991412176988665303531520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (358834291138194590438000028625213372637799470052341920633140291326199273513529421797848699820170148664661893105101398016678422960362833991412176988665303531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34221104730433901828575137007256829513339945798143570006670025951976706839898054294381017667786612383333386717329158593814699455295833014622895907274752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34399873125710556589717087469639414940345857672188685678103436999608866414778727946581647948435778463884857789741999450755609875510239294376592715137537025341 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 358834291138194590438000028625213372637799470052341920633140291326199273513529421797848699820170148664661893105101398016678422960362833991412176988665303531520) * (34221104730433901828575137007256829513339945798143570006670025951976706839898054294381017667786612383333386717329158593814699455295833014622895907274752000000000000000000000 : Int) = (44159896970331358058796381377454325533906344281291896356973745519968576491848072067079997481752214637928973029329771238778194068465404545191795834673647910832670173913801043 : Int) * 358834291138194590438000028625213372637799470052341920633140291326199273513529421797848699820170148664661893105101398016678422960362833991412176988665303531520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogK : Rat) * L2.lo)) = N3.frac (44159896970331358058796381377454325533906344281291896356973745519968576491848072067079997481752214637928973029329771238778194068465404545191795834673647910832670173913801043) (34221104730433901828575137007256829513339945798143570006670025951976706839898054294381017667786612383333386717329158593814699455295833014622895907274752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62635578762222253118320966439053028911746586533094638296171999717953764618465258564812302492502409594419098439472612514877800524348664 : Int) * 932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 + (13042681015249219802202827951968089653228278498832836707952741284950332112848764534333803617911048071708852073530977508373279757630883334589 : Int) * 653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155) * (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 : Int) = (-11466624375236848848950901909246722414722778218919884230776330966108200430389312844941973684962362342285357332744994744979837752219185948983726446452456463937 : Int) * 653368500024324607844535641739295768688229930870186864025942974596801131799922673449658740204313726269499456274839021743928091238310155 * 932037119839466468670129944481073695163115506629459534112052704743374736398777718955451168364078308219901021052211423419943955741202166211460199970559229952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) = N3.frac (-11466624375236848848950901909246722414722778218919884230776330966108200430389312844941973684962362342285357332744994744979837752219185948983726446452456463937) (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (999000982118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11466624375236848848950901909246722414722778218919884230776330966108200430389312844941973684962362342285357332744994744979837752219185948983726446452456463937 : Int) * 999000982118 + (1 : Int) * 119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840) * (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 : Int) = (-11466624375117117805117683801719029374356841242510833420185790447605790874273932806657325002389768345846398919413735171774921887214180976676771939443189653057 : Int) * 119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 * 999000982118 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogUp - q11EdgeS000G002082P02LogDown) / q11EdgeS000G002082P02LogDown)) = N3.frac (-11466624375117117805117683801719029374356841242510833420185790447605790874273932806657325002389768345846398919413735171774921887214180976676771939443189653057) (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11407034910144633942858379002418943171113315266047856668890008650658902279966018098127005889262204127777795572443052864604899818431944338207631969091584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11466624375117117805117683801719029374356841242510833420185790447605790874273932806657325002389768345846398919413735171774921887214180976676771939443189653057 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840) * (11407034910144633942858379002418943171113315266047856668890008650658902279966018098127005889262204127777795572443052864604899818431944338207631969091584000000000000000000000 : Int) = (14719965656788538114347027099584394598279480063530792468608941600175281469611614553685723173858376643872307671329691451310825482541074737681387546352267076226730472462835599 : Int) * 119611430379398196812666676208404457545933156684113973544380097108733091171176473932616233273390049554887297701700466005559474320120944663804058996221767843840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogUp - q11EdgeS000G002082P02LogDown) / q11EdgeS000G002082P02LogDown)) + ((q11EdgeS000G002082P02LogK : Rat) * L2.hi)) = N3.frac (14719965656788538114347027099584394598279480063530792468608941600175281469611614553685723173858376643872307671329691451310825482541074737681387546352267076226730472462835599) (11407034910144633942858379002418943171113315266047856668890008650658902279966018098127005889262204127777795572443052864604899818431944338207631969091584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34221104730433901828575137007256829513339945798143570006670025951976706839898054294381017667786612383333386717329158593814699455295833014622895907274752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418841401607 : Int) * 34221104730433901828575137007256829513339945798143570006670025951976706839898054294381017667786612383333386717329158593814699455295833014622895907274752000000000000000000000 ≤ (44159896970331358058796381377454325533906344281291896356973745519968576491848072067079997481752214637928973029329771238778194068465404545191795834673647910832670173913801043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707097598517168574963217947272480557288620775661345498541845984342208930736602113970965883054428176918470228682757640625788532006636671706160848204422480488397500336570368 rfl
  have hInt115 : (44159896970331358058796381377454325533906344281291896356973745519968576491848072067079997481752214637928973029329771238778194068465404545191795834673647910832670173913801043 : Int) * 1099511627776 < ((1418841401607 : Int)+1) * 34221104730433901828575137007256829513339945798143570006670025951976706839898054294381017667786612383333386717329158593814699455295833014622895907274752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33514007131916733253611919059984348956051325022482224508128179967634497909161452180410051784732184206414916488646400953188910923289196342916735059070329519511602499663429631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogK : Rat) * L2.lo))) = N3.frac (1418841401607) 1099511627776 := root129_rdn_cert (1418841401607 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11407034910144633942858379002418943171113315266047856668890008650658902279966018098127005889262204127777795572443052864604899818431944338207631969091584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418841401609 : Int)-1) * 11407034910144633942858379002418943171113315266047856668890008650658902279966018098127005889262204127777795572443052864604899818431944338207631969091584000000000000000000000 < (14719965656788538114347027099584394598279480063530792468608941600175281469611614553685723173858376643872307671329691451310825482541074737681387546352267076226730472462835599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383725239843539971451606529256323760757150167268917709124151941943859481265711703492612521290267207603226812142063710593136025378095599543847013077621820033913121169997823 rfl
  have hInt119 : (14719965656788538114347027099584394598279480063530792468608941600175281469611614553685723173858376643872307671329691451310825482541074737681387546352267076226730472462835599 : Int) * 1099511627776 ≤ (1418841401609 : Int) * 11407034910144633942858379002418943171113315266047856668890008650658902279966018098127005889262204127777795572443052864604899818431944338207631969091584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10023309670301093971406772473162619410356165098778938959765856708715042798700306394634393367971936920174568760300989154011763793053848738663784956013962179966086878830002176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogUp - q11EdgeS000G002082P02LogDown) / q11EdgeS000G002082P02LogDown)) + ((q11EdgeS000G002082P02LogK : Rat) * L2.hi))) = N3.frac (1418841401609) 1099511627776 := root129_rup_cert (1418841401609 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082P02LogPositive.lo = N3.frac (1418841401607) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G002082P02LogPositive.hi = N3.frac (1418841401609) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418841401607 : Int) * 1099511627776 = (1418841401607 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogK : Rat) * L2.lo))) = q11EdgeS000G002082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418841401609 : Int) * 1099511627776 = (1418841401609 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082P02LogY * q11EdgeS000G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P02LogY) * q11EdgeS000G002082P02LogP6) / ((1 : Rat) - (q11EdgeS000G002082P02LogY ^ 2))))) + ((q11EdgeS000G002082P02LogUp - q11EdgeS000G002082P02LogDown) / q11EdgeS000G002082P02LogDown)) + ((q11EdgeS000G002082P02LogK : Rat) * L2.hi))) = q11EdgeS000G002082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082P02LogValue : QI := ⟨((1418841401607 : Rat) / 1099511627776), ((1418841401609 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P02LogValue_exact : logI q11EdgeS000G002082P02LogArgument = q11EdgeS000G002082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P02LogArgument q11EdgeS000G002082P02LogK q11EdgeS000G002082P02LogPositive q11EdgeS000G002082P02LogValue q11EdgeS000G002082P02LogK_exact q11EdgeS000G002082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02LogArgument = N3.frac (5678704884696619621953005272193875374483641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (5678704884696619621953005272193875374483641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5678704884696619621953005272193875374483640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P02LogPositive.lo = N3.frac (1418841401607) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082P02LogPositive.hi = N3.frac (1418841401609) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082P02LogValue.lo = N3.frac (1418841401607) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082P02LogValue.hi = N3.frac (1418841401609) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418841401607 : Int) * 1099511627776 = (1418841401607 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082P02LogPositive.lo = q11EdgeS000G002082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418841401609 : Int) * 1099511627776 = (1418841401609 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082P02LogPositive.hi = q11EdgeS000G002082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P02AtanMagnitude : Rat := ((2382997011744291636629 : Rat) / 5488780775000000000)
def q11EdgeS000G002082P02AtanReduced : Rat := ((5488780775000000000 : Rat) / 2382997011744291636629)
def q11EdgeS000G002082P02AtanRatio : Rat := ((5488780775000000000 : Rat) / 2382997011744291636629)
def q11EdgeS000G002082P02AtanDown : Rat := ((1266258047 : Rat) / 549755813888)
def q11EdgeS000G002082P02AtanUp : Rat := ((2532516095 : Rat) / 1099511627776)
def q11EdgeS000G002082P02AtanIndex : Nat := 0
theorem q11EdgeS000G002082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P02AtanArgument = q11EdgeS000G002082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P02AtanArgument = N3.frac (2382997011744291636629) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (2382997011744291636629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382997011744291636629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P02AtanMagnitude = N3.frac (2382997011744291636629) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382997011744291636629 : Int) * 5488780775000000000 = (2382997011744291636629 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082P02AtanArgument = q11EdgeS000G002082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P02AtanMagnitude = q11EdgeS000G002082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P02AtanMagnitude = N3.frac (2382997011744291636629) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (2382997011744291636629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377508230969291636628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (2382997011744291636629 : Int) = (5488780775000000000 : Int) * 1 * (2382997011744291636629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P02AtanMagnitude) = N3.frac (5488780775000000000) (2382997011744291636629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P02AtanReduced = N3.frac (5488780775000000000) (2382997011744291636629) := rfl
  have hInt14 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 2382997011744291636629 = (5488780775000000000 : Int) * 2382997011744291636629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P02AtanMagnitude) = q11EdgeS000G002082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P02AtanIndex_exact : atIdx q11EdgeS000G002082P02AtanReduced = q11EdgeS000G002082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P02AtanReduced = N3.frac (5488780775000000000) (2382997011744291636629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382997011744291636629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382997011744291636628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 2382997011744291636629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339086765544291636628 rfl
  have hBridge13 : q11EdgeS000G002082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P02AtanIndex]
theorem q11EdgeS000G002082P02AtanRatio_exact : (q11EdgeS000G002082P02AtanReduced - (q11EdgeS000G002082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P02AtanReduced * ((q11EdgeS000G002082P02AtanIndex : Rat) / 4)) = q11EdgeS000G002082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P02AtanReduced = N3.frac (5488780775000000000) (2382997011744291636629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 2382997011744291636629) * (2382997011744291636629 : Int) = (5488780775000000000 : Int) * 2382997011744291636629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P02AtanReduced - ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (2382997011744291636629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382997011744291636629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P02AtanReduced * ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P02AtanReduced * ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (2382997011744291636629 : Int) = (5488780775000000000 : Int) * 2382997011744291636629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P02AtanReduced - ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P02AtanReduced * ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (2382997011744291636629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P02AtanRatio = N3.frac (5488780775000000000) (2382997011744291636629) := rfl
  have hInt35 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382997011744291636629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 2382997011744291636629 = (5488780775000000000 : Int) * 2382997011744291636629 := rfl
  have hBridge38 : ((q11EdgeS000G002082P02AtanReduced - ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P02AtanReduced * ((q11EdgeS000G002082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P02AtanDown_exact : rdn q11EdgeS000G002082P02AtanRatio = q11EdgeS000G002082P02AtanDown := by
  have hBridge1 : q11EdgeS000G002082P02AtanRatio = N3.frac (5488780775000000000) (2382997011744291636629) := rfl
  have hInt2 : 0 < (2382997011744291636629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2532516094 : Int) * 2382997011744291636629 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229539224007457592874 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((2532516094 : Int)+1) * 2382997011744291636629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2153457787736834043754 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P02AtanRatio) = N3.frac (2532516094) 1099511627776 := root129_rdn_cert (2532516094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2532516094 : Int) * 549755813888 = (1266258047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P02AtanRatio) = q11EdgeS000G002082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P02AtanUp_exact : rup q11EdgeS000G002082P02AtanRatio = q11EdgeS000G002082P02AtanUp := by
  have hBridge1 : q11EdgeS000G002082P02AtanRatio = N3.frac (5488780775000000000) (2382997011744291636629) := rfl
  have hInt2 : 0 < (2382997011744291636629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2532516095 : Int)-1) * 2382997011744291636629 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229539224007457592873 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (2532516095 : Int) * 2382997011744291636629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2153457787736834043755 rfl
  have hBridge5 : (rup q11EdgeS000G002082P02AtanRatio) = N3.frac (2532516095) 1099511627776 := root129_rup_cert (2532516095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P02AtanUp = N3.frac (2532516095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2532516095 : Int) * 1099511627776 = (2532516095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P02AtanRatio) = q11EdgeS000G002082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P02AtanH0 : Rat := ((8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G002082P02AtanH1 : Rat := ((9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G002082P02AtanH2 : Rat := ((19131568375112936793771124923404422470400144729675485957756742248319389637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G002082P02AtanH3 : Rat := ((9043004066887767803187687159417297910701330022975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G002082P02AtanH4 : Rat := ((3324531573255255900154103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P02AtanP1 : Rat := ((1603409441592254209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082P02AtanP2 : Rat := ((2570921837387184461715939386078215681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082P02AtanP3 : Rat := ((4122240347662317617526413831932219451143343561282051329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082P02AtanP4 : Rat := ((6609639093954296544295109924667978700684750883117518251267541424754293761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082P02AtanP5 : Rat := ((10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082P02AtanP6 : Rat := ((16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082P02AtanH6_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 6 0 = q11EdgeS000G002082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P02AtanH5_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 5 1 = q11EdgeS000G002082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1603409441592254209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH6)) = q11EdgeS000G002082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P02AtanDown ^ 2) 5 0 q11EdgeS000G002082P02AtanH6 q11EdgeS000G002082P02AtanH5 q11EdgeS000G002082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c80e3425aa4d105 : q11EdgeS000G002082P02AtanH4 = N3.frac (3324531573255255900154103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanH4_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 4 2 = q11EdgeS000G002082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH4 = N3.frac (3324531573255255900154103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c80e3425aa4d105
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1603409441592254209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1603409441592254209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH5) = N3.frac (-1603409441592254209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1603409441592254209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324531573255255900154103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH5)) = N3.frac (3324531573255255900154103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324531573255255900154103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324531573255255900154103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH5)) = q11EdgeS000G002082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P02AtanDown ^ 2) 4 1 q11EdgeS000G002082P02AtanH5 q11EdgeS000G002082P02AtanH4 q11EdgeS000G002082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f0911292ba0bfc4 : q11EdgeS000G002082P02AtanH3 = N3.frac (9043004066887767803187687159417297910701330022975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanH3_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 3 3 = q11EdgeS000G002082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH3 = N3.frac (9043004066887767803187687159417297910701330022975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1f0911292ba0bfc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P02AtanH4 = N3.frac (3324531573255255900154103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c80e3425aa4d105
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1603409441592254209 : Int) * (3324531573255255900154103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5330585313429028230391859243324774250369527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH4) = N3.frac (-5330585313429028230391859243324774250369527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5330585313429028230391859243324774250369527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043004066887767803187687159417297910701330022975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH4)) = N3.frac (9043004066887767803187687159417297910701330022975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043004066887767803187687159417297910701330022975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043004066887767803187687159417297910701330022975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH4)) = q11EdgeS000G002082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P02AtanDown ^ 2) 3 2 q11EdgeS000G002082P02AtanH4 q11EdgeS000G002082P02AtanH3 q11EdgeS000G002082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7f8351f96a4e156 : q11EdgeS000G002082P02AtanH2 = N3.frac (19131568375112936793771124923404422470400144729675485957756742248319389637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanH2_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 2 4 = q11EdgeS000G002082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH2 = N3.frac (19131568375112936793771124923404422470400144729675485957756742248319389637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f7f8351f96a4e156
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P02AtanH3 = N3.frac (9043004066887767803187687159417297910701330022975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1f0911292ba0bfc4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1603409441592254209 : Int) * (9043004066887767803187687159417297910701330022975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14499638101204999603665365498416758865868236165114630754980010451775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH3) = N3.frac (-14499638101204999603665365498416758865868236165114630754980010451775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14499638101204999603665365498416758865868236165114630754980010451775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131568375112936793771124923404422470400144729675485957756742248319389637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH3)) = N3.frac (19131568375112936793771124923404422470400144729675485957756742248319389637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131568375112936793771124923404422470400144729675485957756742248319389637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131568375112936793771124923404422470400144729675485957756742248319389637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH3)) = q11EdgeS000G002082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P02AtanDown ^ 2) 2 3 q11EdgeS000G002082P02AtanH3 q11EdgeS000G002082P02AtanH2 q11EdgeS000G002082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f396d185066fc1d7 : q11EdgeS000G002082P02AtanH1 = N3.frac (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanH1_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 1 5 = q11EdgeS000G002082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH1 = N3.frac (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f396d185066fc1d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P02AtanH2 = N3.frac (19131568375112936793771124923404422470400144729675485957756742248319389637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f7f8351f96a4e156
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1603409441592254209 : Int) * (19131568375112936793771124923404422470400144729675485957756742248319389637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-30675737365123864191300819361838966568743206924636730681289561464960702522018644605824232133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH2) = N3.frac (-30675737365123864191300819361838966568743206924636730681289561464960702522018644605824232133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-30675737365123864191300819361838966568743206924636730681289561464960702522018644605824232133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH2)) = N3.frac (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH2)) = q11EdgeS000G002082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P02AtanDown ^ 2) 1 4 q11EdgeS000G002082P02AtanH2 q11EdgeS000G002082P02AtanH1 q11EdgeS000G002082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7dfe389040330d4c : q11EdgeS000G002082P02AtanH0 = N3.frac (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanH0_exact : hsum (-q11EdgeS000G002082P02AtanDown ^ 2) 0 6 = q11EdgeS000G002082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge8 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (-1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P02AtanH0 = N3.frac (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7dfe389040330d4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P02AtanH1 = N3.frac (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f396d185066fc1d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1603409441592254209 : Int) * (9636942083983928411941473037562797115588602051019379852678822839480190442721852337904305153938747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15451963925537565219103808098202159793658914494116846406892674139907797640185661937427275501770660242151042838936123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH1) = N3.frac (-15451963925537565219103808098202159793658914494116846406892674139907797640185661937427275501770660242151042838936123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15451963925537565219103808098202159793658914494116846406892674139907797640185661937427275501770660242151042838936123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH1)) = N3.frac (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P02AtanDown ^ 2)) * q11EdgeS000G002082P02AtanH1)) = q11EdgeS000G002082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P02AtanDown ^ 2) 0 5 q11EdgeS000G002082P02AtanH1 q11EdgeS000G002082P02AtanH0 q11EdgeS000G002082P02AtanH1_exact hBridge33
theorem q11EdgeS000G002082P02AtanP0_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea7b06776963a45f : q11EdgeS000G002082P02AtanP1 = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanP1_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP1 = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea7b06776963a45f
  have hBridge2 : q11EdgeS000G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge10 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1603409441592254209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02AtanP0 * (q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1603409441592254209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1603409441592254209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P02AtanP0 * (q11EdgeS000G002082P02AtanDown ^ 2)) = q11EdgeS000G002082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02AtanDown ^ 2) 0 q11EdgeS000G002082P02AtanP0 q11EdgeS000G002082P02AtanP1 q11EdgeS000G002082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eee9f0e01f57a0ce : q11EdgeS000G002082P02AtanP2 = N3.frac (2570921837387184461715939386078215681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanP2_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP2 = N3.frac (2570921837387184461715939386078215681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eee9f0e01f57a0ce
  have hBridge2 : q11EdgeS000G002082P02AtanP1 = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea7b06776963a45f
  have hBridge3 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge10 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1603409441592254209 : Int) * (1603409441592254209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2570921837387184461715939386078215681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02AtanP1 * (q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (2570921837387184461715939386078215681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2570921837387184461715939386078215681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2570921837387184461715939386078215681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P02AtanP1 * (q11EdgeS000G002082P02AtanDown ^ 2)) = q11EdgeS000G002082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02AtanDown ^ 2) 1 q11EdgeS000G002082P02AtanP1 q11EdgeS000G002082P02AtanP2 q11EdgeS000G002082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32f5a42d2fd44271 : q11EdgeS000G002082P02AtanP3 = N3.frac (4122240347662317617526413831932219451143343561282051329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanP3_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP3 = N3.frac (4122240347662317617526413831932219451143343561282051329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32f5a42d2fd44271
  have hBridge2 : q11EdgeS000G002082P02AtanP2 = N3.frac (2570921837387184461715939386078215681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eee9f0e01f57a0ce
  have hBridge3 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge10 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2570921837387184461715939386078215681 : Int) * (1603409441592254209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4122240347662317617526413831932219451143343561282051329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02AtanP2 * (q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (4122240347662317617526413831932219451143343561282051329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4122240347662317617526413831932219451143343561282051329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4122240347662317617526413831932219451143343561282051329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P02AtanP2 * (q11EdgeS000G002082P02AtanDown ^ 2)) = q11EdgeS000G002082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02AtanDown ^ 2) 2 q11EdgeS000G002082P02AtanP2 q11EdgeS000G002082P02AtanP3 q11EdgeS000G002082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8d8a784fe0fc0a8 : q11EdgeS000G002082P02AtanP4 = N3.frac (6609639093954296544295109924667978700684750883117518251267541424754293761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanP4_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP4 = N3.frac (6609639093954296544295109924667978700684750883117518251267541424754293761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8d8a784fe0fc0a8
  have hBridge2 : q11EdgeS000G002082P02AtanP3 = N3.frac (4122240347662317617526413831932219451143343561282051329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32f5a42d2fd44271
  have hBridge3 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge10 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4122240347662317617526413831932219451143343561282051329 : Int) * (1603409441592254209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6609639093954296544295109924667978700684750883117518251267541424754293761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02AtanP3 * (q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (6609639093954296544295109924667978700684750883117518251267541424754293761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6609639093954296544295109924667978700684750883117518251267541424754293761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6609639093954296544295109924667978700684750883117518251267541424754293761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P02AtanP3 * (q11EdgeS000G002082P02AtanDown ^ 2)) = q11EdgeS000G002082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02AtanDown ^ 2) 3 q11EdgeS000G002082P02AtanP3 q11EdgeS000G002082P02AtanP4 q11EdgeS000G002082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ac9c35be90a9b21 : q11EdgeS000G002082P02AtanP5 = N3.frac (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanP5_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP5 = N3.frac (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ac9c35be90a9b21
  have hBridge2 : q11EdgeS000G002082P02AtanP4 = N3.frac (6609639093954296544295109924667978700684750883117518251267541424754293761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8d8a784fe0fc0a8
  have hBridge3 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge10 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6609639093954296544295109924667978700684750883117518251267541424754293761 : Int) * (1603409441592254209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02AtanP4 * (q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P02AtanP4 * (q11EdgeS000G002082P02AtanDown ^ 2)) = q11EdgeS000G002082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02AtanDown ^ 2) 4 q11EdgeS000G002082P02AtanP4 q11EdgeS000G002082P02AtanP5 q11EdgeS000G002082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_954fb862ef17c787 : q11EdgeS000G002082P02AtanP6 = N3.frac (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanP6_exact : (q11EdgeS000G002082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P02AtanP6 = N3.frac (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_954fb862ef17c787
  have hBridge2 : q11EdgeS000G002082P02AtanP5 = N3.frac (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ac9c35be90a9b21
  have hBridge3 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1266258047 : Int) * (1266258047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1603409441592254209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P02AtanDown ^ 2) = (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanDown) := pow_two q11EdgeS000G002082P02AtanDown
  have hBridge10 : (q11EdgeS000G002082P02AtanDown ^ 2) = N3.frac (1603409441592254209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10597957728763591675001832525338369630067126043726611169215003363257146715567384871774690049 : Int) * (1603409441592254209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P02AtanP5 * (q11EdgeS000G002082P02AtanDown ^ 2)) = N3.frac (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P02AtanP5 * (q11EdgeS000G002082P02AtanDown ^ 2)) = q11EdgeS000G002082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P02AtanDown ^ 2) 5 q11EdgeS000G002082P02AtanP5 q11EdgeS000G002082P02AtanP6 q11EdgeS000G002082P02AtanP5_exact hBridge19
def q11EdgeS000G002082P02AtanSeries : QI := ⟨((43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Rat) / (45045 * 2 ^ 507)), ((43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G002082P02AtanShifted : QI := ⟨((43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Rat) / (45045 * 2 ^ 507)), ((43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G002082P02AtanPositive : QI := ⟨((564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G002082P02AtanValue : QI := ⟨((862288157281 : Rat) / 549755813888), ((431144078641 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a9af0ccdfed61fd6 : q11EdgeS000G002082P02AtanSeries.lo = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bde5e47d2315a6ea : q11EdgeS000G002082P02AtanSeries.hi = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanSeries_exact : atser q11EdgeS000G002082P02AtanRatio = q11EdgeS000G002082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P02AtanRatio q11EdgeS000G002082P02AtanDown q11EdgeS000G002082P02AtanUp q11EdgeS000G002082P02AtanH0 q11EdgeS000G002082P02AtanP6 q11EdgeS000G002082P02AtanSeries
    q11EdgeS000G002082P02AtanDown_exact q11EdgeS000G002082P02AtanUp_exact q11EdgeS000G002082P02AtanH0_exact q11EdgeS000G002082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02AtanDown = N3.frac (1266258047) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P02AtanUp = N3.frac (2532516095) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P02AtanH0 = N3.frac (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7dfe389040330d4c
  have hBridge7 : q11EdgeS000G002082P02AtanP6 = N3.frac (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_954fb862ef17c787
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1266258047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266258047 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1266258047 : Int) * (8737773442148514172549780828799749595254689321703923336237806652651391352249581239525290257407777121845035672087600580037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (11064275933983445040084706482554012276576243368092564675982209379549958185532243796929133248453299140918775906782977523393718807739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanH0) = N3.frac (11064275933983445040084706482554012276576243368092564675982209379549958185532243796929133248453299140918775906782977523393718807739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1266258047 : Int) * (16992865483895145220431259498905608980242055924853255523585988461767258522301087666709421962846838090190666241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) = N3.frac (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) / (13 : Rat)) = N3.frac (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((11064275933983445040084706482554012276576243368092564675982209379549958185532243796929133248453299140918775906782977523393718807739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanH0) - ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) / (13 : Rat))) = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((11064275933983445040084706482554012276576243368092564675982209379549958185532243796929133248453299140918775906782977523393718807739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21517352660570776539604671150834415064666967322669462100887956186161942944993081214823259571173343760210042891957491327 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (43471638768783397294042508543847432983116230747439661035058842189856061298729150786688603730568107056353094817285030210355664308656619756066020371377110263 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanH0) + ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) / (13 : Rat))) = N3.frac (43471638768783397294042508543847432983116230747439661035058842189856061298729150786688603730568107056353094817285030210355664308656619756066020371377110263) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2532516095 : Int) * 549755813888 - (1266258047 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082P02AtanUp - q11EdgeS000G002082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((43471638768783397294042508543847432983116230747439661035058842189856061298729150786688603730568107056353094817285030210355664308656619756066020371377110263 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanH0) + ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P02AtanUp - q11EdgeS000G002082P02AtanDown)) = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P02AtanSeries.lo = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9af0ccdfed61fd6
  have hBridge52 : q11EdgeS000G002082P02AtanSeries.hi = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bde5e47d2315a6ea
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanH0) - ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) / (13 : Rat))) = q11EdgeS000G002082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanH0) + ((q11EdgeS000G002082P02AtanDown * q11EdgeS000G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P02AtanUp - q11EdgeS000G002082P02AtanDown)) = q11EdgeS000G002082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3c1c8d3bda20f34 : q11EdgeS000G002082P02AtanShifted.lo = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d05bfc222557a71 : q11EdgeS000G002082P02AtanShifted.hi = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanShifted_exact : atanS q11EdgeS000G002082P02AtanReduced = q11EdgeS000G002082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P02AtanReduced q11EdgeS000G002082P02AtanRatio q11EdgeS000G002082P02AtanIndex q11EdgeS000G002082P02AtanSeries q11EdgeS000G002082P02AtanShifted
    q11EdgeS000G002082P02AtanIndex_exact q11EdgeS000G002082P02AtanRatio_exact q11EdgeS000G002082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02AtanSeries.lo = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9af0ccdfed61fd6
  have hBridge5 : q11EdgeS000G002082P02AtanSeries.hi = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bde5e47d2315a6ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P02AtanSeries.lo) = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P02AtanSeries.hi) = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P02AtanShifted.lo = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3c1c8d3bda20f34
  have hBridge17 : q11EdgeS000G002082P02AtanShifted.hi = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d05bfc222557a71
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P02AtanSeries.lo) = q11EdgeS000G002082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P02AtanSeries.hi) = q11EdgeS000G002082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7784316be8b776ca : q11EdgeS000G002082P02AtanPositive.lo = N3.frac (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5850d7681b0982bc : q11EdgeS000G002082P02AtanPositive.hi = N3.frac (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P02AtanPositive_exact : atanP q11EdgeS000G002082P02AtanMagnitude = q11EdgeS000G002082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P02AtanMagnitude q11EdgeS000G002082P02AtanReduced q11EdgeS000G002082P02AtanShifted q11EdgeS000G002082P02AtanPositive
    q11EdgeS000G002082P02AtanReduced_exact q11EdgeS000G002082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02AtanMagnitude = N3.frac (2382997011744291636629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (2382997011744291636629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377508230969291636628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P02AtanShifted.lo = N3.frac (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3c1c8d3bda20f34
  have hBridge24 : q11EdgeS000G002082P02AtanShifted.hi = N3.frac (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d05bfc222557a71
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (43471638785948822519748547369846462184292155581722571598577351160858347095399667141075364272355117360612737864269210399853193767680723035420700646233292023 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P02AtanShifted.hi) = N3.frac (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (43471638768783397294042508543847283867862292991958241574687766907359663156645604687316244577031736954088486015232211485166836077384361500468779105962214153 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P02AtanShifted.lo) = N3.frac (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P02AtanPositive.lo = N3.frac (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7784316be8b776ca
  have hBridge46 : q11EdgeS000G002082P02AtanPositive.hi = N3.frac (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5850d7681b0982bc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P02AtanShifted.hi) = q11EdgeS000G002082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P02AtanShifted.lo) = q11EdgeS000G002082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P02AtanValue_exact : atanI q11EdgeS000G002082P02AtanArgument = q11EdgeS000G002082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P02AtanArgument q11EdgeS000G002082P02AtanMagnitude q11EdgeS000G002082P02AtanPositive q11EdgeS000G002082P02AtanValue
    q11EdgeS000G002082P02AtanMagnitude_exact q11EdgeS000G002082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02AtanArgument = N3.frac (2382997011744291636629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (2382997011744291636629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382997011744291636629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P02AtanPositive.lo = N3.frac (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7784316be8b776ca
  have hBridge10 : q11EdgeS000G002082P02AtanPositive.hi = N3.frac (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5850d7681b0982bc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724576314562 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121210874973427151542801879548912867679605648278464715402026430908879999638346047403321125758994627793311338802479374205945308058453137002584811465043025742201263275114496 rfl
  have hInt13 : (564634051773900742489731813360173484090526234555266254854160004176713783459873551334341816878957761622282669056186347016243747749724890882218782949188114862073148675101221 : Int) * 1099511627776 < ((1724576314562 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 238774183455971555817413281324132063501055096262574965853527425721711667498002989033975996576992561559378335725171854794567854346599127475167101438432174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P02AtanPositive.lo) = N3.frac (1724576314562) 1099511627776 := root129_rdn_cert (1724576314562 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724576314564 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121210876952465939386538220235145345963016033940196891918118524337059010053937338094235650040347390264747478499446188253063331112681617821520925345269567210190240871350271 rfl
  have hInt17 : (564634051774228146994890694776168423380738219298797821864339766339312679298454826752553352174160292716153653490060134413253746829041468131937686376040934279821710485712347 : Int) * 1099511627776 ≤ (1724576314564 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 238774181476932767973676940637899585217644710600842789337435332293532657082411698343061472295639799087942196028205040747449831292370646656230987558205632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G002082P02AtanPositive.hi) = N3.frac (1724576314564) 1099511627776 := root129_rup_cert (1724576314564 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P02AtanValue.lo = N3.frac (862288157281) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G002082P02AtanValue.hi = N3.frac (431144078641) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724576314562 : Int) * 549755813888 = (862288157281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P02AtanPositive.lo) = q11EdgeS000G002082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724576314564 : Int) * 274877906944 = (431144078641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P02AtanPositive.hi) = q11EdgeS000G002082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P02 : EV := ⟨⟨((-368046523581 : Rat) / 549755813888), ((-736093047159 : Rat) / 1099511627776)⟩, ⟨((1418841401607 : Rat) / 2199023255552), ((1418841401609 : Rat) / 2199023255552)⟩, ⟨((862288157281 : Rat) / 549755813888), ((431144078641 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G002082P02AtU_exact : edge q11EdgeS000G002082P02U q11EdgeS000G002082Y = q11EdgeS000G002082P02 := by
  refine q11Edge082_exact q11EdgeS000G002082P02U q11EdgeS000G002082Y q11EdgeS000G002082P02LogArgument q11EdgeS000G002082P02AtanArgument q11EdgeS000G002082P02LogValue q11EdgeS000G002082P02AtanValue q11EdgeS000G002082P02
    q11EdgeS000G002082P02LogArgument_exact q11EdgeS000G002082P02AtanArgument_exact q11EdgeS000G002082P02LogValue_exact q11EdgeS000G002082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P02U = N3.frac (2382997011744291636629) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (2382997011744291636629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382997011744291636629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P02LogValue.lo = N3.frac (1418841401607) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082P02LogValue.hi = N3.frac (1418841401609) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418841401607 : Int) * (2199023255552 : Int) = (1418841401607 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) = N3.frac (1418841401607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418841401609 : Int) * (2199023255552 : Int) = (1418841401609 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) = N3.frac (1418841401609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P02AtanValue.lo = N3.frac (862288157281) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G002082P02AtanValue.hi = N3.frac (431144078641) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418841401607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780181853945 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780181853945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382997011744291636629 : Int) * (-780181853945 : Int) * (549757835187229845299283361792000 : Int) = (-371834205313611277467194298030281 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) - (1 : Rat))) = N3.frac (-371834205313611277467194298030281) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (862288157281 : Int) * (2147491543700116583200325632 : Int) = (14790345813106653352421875 : Int) * 250000919180470121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.lo) = N3.frac (14790345813106653352421875) (2147491543700116583200325632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147491543700116583200325632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-371834205313611277467194298030281 : Int) * 2147491543700116583200325632 + (14790345813106653352421875 : Int) * 549757835187229845299283361792000) * (549757835187229845299283361792000 : Int) = (-368047876785455974208974298030281 : Int) * 549757835187229845299283361792000 * 2147491543700116583200325632 := rfl
  have hBridge57 : ((q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.lo)) = N3.frac (-368047876785455974208974298030281) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418841401609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780181853943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780181853943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382997011744291636629 : Int) * (-780181853943 : Int) * (2748789175936149226496416808960000 : Int) = (-1859171026563290393312482906878147 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1859171026563290393312482906878147) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (431144078641 : Int) * (1073745771850058291600162816 : Int) = (7395172906561902896171875 : Int) * 250000919180470121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.hi) = N3.frac (7395172906561902896171875) (1073745771850058291600162816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073745771850058291600162816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1859171026563290393312482906878147 : Int) * 1073745771850058291600162816 + (7395172906561902896171875 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (-1840239383922491921898282906878147 : Int) * 2748789175936149226496416808960000 * 1073745771850058291600162816 := rfl
  have hBridge77 : ((q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.hi)) = N3.frac (-1840239383922491921898282906878147) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549757835187229845299283361792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-736093047162 : Int) * 549757835187229845299283361792000 ≤ (-368047876785455974208974298030281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275221091126147221739351985618944 rfl
  have hInt80 : (-368047876785455974208974298030281 : Int) * 1099511627776 < ((-736093047162 : Int)+1) * 549757835187229845299283361792000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274536744061082623559931376173055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.lo))) = N3.frac (-736093047162) 1099511627776 := root129_rdn_cert (-736093047162 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-736093047159 : Int)-1) * 2748789175936149226496416808960000 < (-1840239383922491921898282906878147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142932863632760887861556100988927 rfl
  have hInt84 : (-1840239383922491921898282906878147 : Int) * 1099511627776 ≤ (-736093047159 : Int) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1605856312303388338634860707971072 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.hi))) = N3.frac (-736093047159) 1099511627776 := root129_rup_cert (-736093047159 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P02.g.lo = N3.frac (-368046523581) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-736093047162 : Int) * 549755813888 = (-368046523581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.lo))) = q11EdgeS000G002082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P02.g.hi = N3.frac (-736093047159) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-736093047159 : Int) * 1099511627776 = (-736093047159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P02AtanValue.hi))) = q11EdgeS000G002082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P02.l.lo = N3.frac (1418841401607) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418841401607 : Int) * 2199023255552 = (1418841401607 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.lo) = q11EdgeS000G002082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P02.l.hi = N3.frac (1418841401609) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418841401609 : Int) * 2199023255552 = (1418841401609 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P02LogValue.hi) = q11EdgeS000G002082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P02.a.lo = N3.frac (862288157281) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862288157281 : Int) * 549755813888 = (862288157281 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G002082P02AtanValue.lo = q11EdgeS000G002082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P02.a.hi = N3.frac (431144078641) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431144078641 : Int) * 274877906944 = (431144078641 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G002082P02AtanValue.hi = q11EdgeS000G002082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P02_exact : edge (q11EdgeS000G002082X - pinnedEdge 2) q11EdgeS000G002082Y = q11EdgeS000G002082P02 := by
  rw [q11EdgeS000G002082P02U_exact]
  exact q11EdgeS000G002082P02AtU_exact

end Li2Lean.P0.Q11Data
end
