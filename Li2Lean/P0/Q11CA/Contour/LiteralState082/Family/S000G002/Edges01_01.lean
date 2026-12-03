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
def q11EdgeS000G002082P01U : Rat := ((1269623793116042731127 : Rat) / 625002297951175302500)
def q11EdgeS000G002082P01LogArgument : Rat := ((1611952107724967076300703974869413214690129 : Rat) / 390627872444249707729074141085966506250000)
def q11EdgeS000G002082P01AtanArgument : Rat := ((1269623793116042731127 : Rat) / 2744390387500000000)
theorem q11EdgeS000G002082P01U_exact : q11EdgeS000G002082X - pinnedEdge 1 = q11EdgeS000G002082P01U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (12 : Int) * 1250004595902350605000) * (625002297951175302500 : Int) = (1269623793116042731127 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 1) = N3.frac (1269623793116042731127) (625002297951175302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P01U = N3.frac (1269623793116042731127) (625002297951175302500) := rfl
  have hInt9 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269623793116042731127 : Int) * 625002297951175302500 = (1269623793116042731127 : Int) * 625002297951175302500 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 1) = q11EdgeS000G002082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P01LogArgument_exact : q11EdgeS000G002082P01U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P01LogArgument := by
  have hBridge1 : q11EdgeS000G002082P01U = N3.frac (1269623793116042731127) (625002297951175302500) := rfl
  have hInt2 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269623793116042731127 : Int) * (1269623793116042731127 : Int) * (390627872444249707729074141085966506250000 : Int) = (1611944576046368073900547724869413214690129 : Int) * 625002297951175302500 * 625002297951175302500 := rfl
  have hBridge6 : (q11EdgeS000G002082P01U * q11EdgeS000G002082P01U) = N3.frac (1611944576046368073900547724869413214690129) (390627872444249707729074141085966506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01U ^ 2) = (q11EdgeS000G002082P01U * q11EdgeS000G002082P01U) := pow_two q11EdgeS000G002082P01U
  have hBridge8 : (q11EdgeS000G002082P01U ^ 2) = N3.frac (1611944576046368073900547724869413214690129) (390627872444249707729074141085966506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611944576046368073900547724869413214690129 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 390627872444249707729074141085966506250000) * (390627872444249707729074141085966506250000 : Int) = (1611952107724967076300703974869413214690129 : Int) * 390627872444249707729074141085966506250000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P01U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (1611952107724967076300703974869413214690129) (390627872444249707729074141085966506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P01LogArgument = N3.frac (1611952107724967076300703974869413214690129) (390627872444249707729074141085966506250000) := rfl
  have hInt23 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1611952107724967076300703974869413214690129 : Int) * 390627872444249707729074141085966506250000 = (1611952107724967076300703974869413214690129 : Int) * 390627872444249707729074141085966506250000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P01U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P01AtanArgument_exact : q11EdgeS000G002082P01U / q11EdgeS000G002082Y = q11EdgeS000G002082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P01U = N3.frac (1269623793116042731127) (625002297951175302500) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269623793116042731127 : Int) * 250000919180470121 * (2744390387500000000 : Int) = (1269623793116042731127 : Int) * 625002297951175302500 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P01U / q11EdgeS000G002082Y) = N3.frac (1269623793116042731127) (2744390387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P01AtanArgument = N3.frac (1269623793116042731127) (2744390387500000000) := rfl
  have hInt10 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269623793116042731127 : Int) * 2744390387500000000 = (1269623793116042731127 : Int) * 2744390387500000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P01U / q11EdgeS000G002082Y) = q11EdgeS000G002082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P01LogK : Int := 2
def q11EdgeS000G002082P01LogDown : Rat := ((1134302113909 : Rat) / 1099511627776)
def q11EdgeS000G002082P01LogUp : Rat := ((567151056955 : Rat) / 549755813888)
def q11EdgeS000G002082P01LogY : Rat := ((34790486133 : Rat) / 2233813741685)
theorem q11EdgeS000G002082P01LogK_exact : logRed q11EdgeS000G002082P01LogArgument = q11EdgeS000G002082P01LogK := by
  have hBridge1 : q11EdgeS000G002082P01LogArgument = N3.frac (1611952107724967076300703974869413214690129) (390627872444249707729074141085966506250000) := rfl
  have hInt2 : (390627872444249707729074141085966506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-82771406230343562159301356909984389464031 : Int) * 1611952107724967076300703974869413214690129 + (341561757735052417579295192290622476109369 : Int) * 390627872444249707729074141085966506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P01LogArgument.num = (1611952107724967076300703974869413214690129 : Int) ∧ q11EdgeS000G002082P01LogArgument.den = (390627872444249707729074141085966506250000 : Nat) := N3.canonical hInt2 (-82771406230343562159301356909984389464031) (341561757735052417579295192290622476109369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1611952107724967076300703974869413214690129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1611952107724967076300703974869413214690129 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1611952107724967076300703974869413214690129 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390627872444249707729074141085966506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390627872444249707729074141085966506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390627872444249707729074141085966506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1611952107724967076300703974869413214690129 : Int) * 1 * (1562511489776998830916296564343866025000000 : Int) = (1611952107724967076300703974869413214690129 : Int) * 390627872444249707729074141085966506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P01LogArgument / pow2z (2 : Int)) = N3.frac (1611952107724967076300703974869413214690129) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1611952107724967076300703974869413214690129 : Int) * 3 ≤ (4 : Int) * 1562511489776998830916296564343866025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414189635933094094763074332767224455929613 rfl
  have hBridge42 : (q11EdgeS000G002082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt45 : (2 : Int) * 1562511489776998830916296564343866025000000 ≤ (1611952107724967076300703974869413214690129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710833343620903567069518795920507594070387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1611952107724967076300703974869413214690129 : Int) - (Nat.log2 390627872444249707729074141085966506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G002082P01LogDown_exact : rdn (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK) = q11EdgeS000G002082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogArgument = N3.frac (1611952107724967076300703974869413214690129) (390627872444249707729074141085966506250000) := rfl
  have hInt10 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1611952107724967076300703974869413214690129 : Int) * 1 * (1562511489776998830916296564343866025000000 : Int) = (1611952107724967076300703974869413214690129 : Int) * 390627872444249707729074141085966506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK) = N3.frac (1611952107724967076300703974869413214690129) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562511489776998830916296564343866025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134302113909 : Int) * 1562511489776998830916296564343866025000000 ≤ (1611952107724967076300703974869413214690129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482037265217763490580652982923650504423104 rfl
  have hInt18 : (1611952107724967076300703974869413214690129 : Int) * 1099511627776 < ((1134302113909 : Int)+1) * 1562511489776998830916296564343866025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080474224559235340335643581420215520576895 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK)) = N3.frac (1134302113909) 1099511627776 := root129_rdn_cert (1134302113909 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P01LogDown = N3.frac (1134302113909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134302113909 : Int) * 1099511627776 = (1134302113909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK)) = q11EdgeS000G002082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P01LogUp_exact : rup (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK) = q11EdgeS000G002082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogArgument = N3.frac (1611952107724967076300703974869413214690129) (390627872444249707729074141085966506250000) := rfl
  have hInt10 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1611952107724967076300703974869413214690129 : Int) * 1 * (1562511489776998830916296564343866025000000 : Int) = (1611952107724967076300703974869413214690129 : Int) * 390627872444249707729074141085966506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK) = N3.frac (1611952107724967076300703974869413214690129) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562511489776998830916296564343866025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134302113910 : Int)-1) * 1562511489776998830916296564343866025000000 < (1611952107724967076300703974869413214690129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482037265217763490580652982923650504423103 rfl
  have hInt18 : (1611952107724967076300703974869413214690129 : Int) * 1099511627776 ≤ (1134302113910 : Int) * 1562511489776998830916296564343866025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1080474224559235340335643581420215520576896 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK)) = N3.frac (1134302113910) 1099511627776 := root129_rup_cert (1134302113910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P01LogUp = N3.frac (567151056955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134302113910 : Int) * 549755813888 = (567151056955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P01LogArgument / pow2z q11EdgeS000G002082P01LogK)) = q11EdgeS000G002082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P01LogY_exact : logCoordinate q11EdgeS000G002082P01LogDown = q11EdgeS000G002082P01LogY := by
  have hBridge1 : q11EdgeS000G002082P01LogDown = N3.frac (1134302113909) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134302113909 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34790486133 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P01LogDown - (1 : Rat)) = N3.frac (34790486133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134302113909 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233813741685 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P01LogDown + (1 : Rat)) = N3.frac (2233813741685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34790486133 : Int) * 1099511627776 * (2233813741685 : Int) = (34790486133 : Int) * 1099511627776 * (2233813741685 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P01LogDown - (1 : Rat)) / (q11EdgeS000G002082P01LogDown + (1 : Rat))) = N3.frac (34790486133) (2233813741685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P01LogDown = ((q11EdgeS000G002082P01LogDown - (1 : Rat)) / (q11EdgeS000G002082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P01LogDown = N3.frac (34790486133) (2233813741685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt23 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34790486133 : Int) * 2233813741685 = (34790486133 : Int) * 2233813741685 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P01LogDown = q11EdgeS000G002082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P01LogH0 : Rat := ((238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068 : Rat) / 238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125)
def q11EdgeS000G002082P01LogH1 : Rat := ((47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261 : Rat) / 143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375)
def q11EdgeS000G002082P01LogH2 : Rat := ((1913717040344448671570375782952906898057672353761347874946864789550939939808 : Rat) / 9566927320318889648847351867688555427294121124074518502911113131649307703125)
def q11EdgeS000G002082P01LogH3 : Rat := ((273944421589855829786932245075956710282633847322247 : Rat) / 1917249168800971091116603446231250028231041762248125)
def q11EdgeS000G002082P01LogH4 : Rat := ((54900055559276473160674676 : Rat) / 494002459421533250757283275)
def q11EdgeS000G002082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P01LogP1 : Rat := ((1210377925370465293689 : Rat) / 4989923832540739906639225)
def q11EdgeS000G002082P01LogP2 : Rat := ((1465014722224111652056859364478077023228721 : Rat) / 24899339854558066118397447353652597769234308600625)
def q11EdgeS000G002082P01LogP3 : Rat := ((1773221480122808755712367698050164960754096822996316000284841769 : Rat) / 124245809354790774660355219060890330224598975637331409128715754956484515625)
def q11EdgeS000G002082P01LogP4 : Rat := ((2146268136333391023320307132675548166772961382708036881510338245326123038607479295841 : Rat) / 619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625)
def q11EdgeS000G002082P01LogP5 : Rat := ((2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449 : Rat) / 3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625)
def q11EdgeS000G002082P01LogP6 : Rat := ((3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361 : Rat) / 15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625)
theorem q11EdgeS000G002082P01LogH6_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 6 0 = q11EdgeS000G002082P01LogH6 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P01LogH5_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 5 1 = q11EdgeS000G002082P01LogH5 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210377925370465293689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989923832540739906639225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH6)) = q11EdgeS000G002082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 5 0 q11EdgeS000G002082P01LogH6 q11EdgeS000G002082P01LogH5 q11EdgeS000G002082P01LogH6_exact hBridge32
theorem q11EdgeS000G002082P01LogH4_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 4 2 = q11EdgeS000G002082P01LogH4 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH4 = N3.frac (54900055559276473160674676) (494002459421533250757283275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54889162157948138973031475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210377925370465293689 : Int) * (1 : Int) * (54889162157948138973031475 : Int) = (1210377925370465293689 : Int) * 4989923832540739906639225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH5) = N3.frac (1210377925370465293689) (54889162157948138973031475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54889162157948138973031475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (494002459421533250757283275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54889162157948138973031475 + (1210377925370465293689 : Int) * 9) * (494002459421533250757283275 : Int) = (54900055559276473160674676 : Int) * 9 * 54889162157948138973031475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH5)) = N3.frac (54900055559276473160674676) (494002459421533250757283275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (494002459421533250757283275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (494002459421533250757283275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54900055559276473160674676 : Int) * 494002459421533250757283275 = (54900055559276473160674676 : Int) * 494002459421533250757283275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH5)) = q11EdgeS000G002082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 4 1 q11EdgeS000G002082P01LogH5 q11EdgeS000G002082P01LogH4 q11EdgeS000G002082P01LogH5_exact hBridge32
theorem q11EdgeS000G002082P01LogH3_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 3 3 = q11EdgeS000G002082P01LogH3 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH3 = N3.frac (273944421589855829786932245075956710282633847322247) (1917249168800971091116603446231250028231041762248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P01LogH4 = N3.frac (54900055559276473160674676) (494002459421533250757283275) := rfl
  have hInt19 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494002459421533250757283275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273892738400138727302371920890178575461577394606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210377925370465293689 : Int) * (54900055559276473160674676 : Int) * (273892738400138727302371920890178575461577394606875 : Int) = (7383312816728926365760597968304974436636102196 : Int) * 4989923832540739906639225 * 494002459421533250757283275 := rfl
  have hBridge23 : ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH4) = N3.frac (7383312816728926365760597968304974436636102196) (273892738400138727302371920890178575461577394606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273892738400138727302371920890178575461577394606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1917249168800971091116603446231250028231041762248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273892738400138727302371920890178575461577394606875 + (7383312816728926365760597968304974436636102196 : Int) * 7) * (1917249168800971091116603446231250028231041762248125 : Int) = (273944421589855829786932245075956710282633847322247 : Int) * 7 * 273892738400138727302371920890178575461577394606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH4)) = N3.frac (273944421589855829786932245075956710282633847322247) (1917249168800971091116603446231250028231041762248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1917249168800971091116603446231250028231041762248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1917249168800971091116603446231250028231041762248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273944421589855829786932245075956710282633847322247 : Int) * 1917249168800971091116603446231250028231041762248125 = (273944421589855829786932245075956710282633847322247 : Int) * 1917249168800971091116603446231250028231041762248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH4)) = q11EdgeS000G002082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 3 2 q11EdgeS000G002082P01LogH4 q11EdgeS000G002082P01LogH3 q11EdgeS000G002082P01LogH4_exact hBridge32
theorem q11EdgeS000G002082P01LogH2_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 2 4 = q11EdgeS000G002082P01LogH2 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH2 = N3.frac (1913717040344448671570375782952906898057672353761347874946864789550939939808) (9566927320318889648847351867688555427294121124074518502911113131649307703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P01LogH3 = N3.frac (273944421589855829786932245075956710282633847322247) (1917249168800971091116603446231250028231041762248125) := rfl
  have hInt19 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1917249168800971091116603446231250028231041762248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210377925370465293689 : Int) * (273944421589855829786932245075956710282633847322247 : Int) * (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) = (331576280670741800905409415195812598848128946444174364642163221078399183 : Int) * 4989923832540739906639225 * 1917249168800971091116603446231250028231041762248125 := rfl
  have hBridge23 : ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH3) = N3.frac (331576280670741800905409415195812598848128946444174364642163221078399183) (9566927320318889648847351867688555427294121124074518502911113131649307703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9566927320318889648847351867688555427294121124074518502911113131649307703125 + (331576280670741800905409415195812598848128946444174364642163221078399183 : Int) * 5) * (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) = (1913717040344448671570375782952906898057672353761347874946864789550939939808 : Int) * 5 * 9566927320318889648847351867688555427294121124074518502911113131649307703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH3)) = N3.frac (1913717040344448671570375782952906898057672353761347874946864789550939939808) (9566927320318889648847351867688555427294121124074518502911113131649307703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1913717040344448671570375782952906898057672353761347874946864789550939939808 : Int) * 9566927320318889648847351867688555427294121124074518502911113131649307703125 = (1913717040344448671570375782952906898057672353761347874946864789550939939808 : Int) * 9566927320318889648847351867688555427294121124074518502911113131649307703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH3)) = q11EdgeS000G002082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 2 3 q11EdgeS000G002082P01LogH3 q11EdgeS000G002082P01LogH2 q11EdgeS000G002082P01LogH3_exact hBridge32
theorem q11EdgeS000G002082P01LogH1_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 1 5 = q11EdgeS000G002082P01LogH1 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH1 = N3.frac (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261) (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P01LogH2 = N3.frac (1913717040344448671570375782952906898057672353761347874946864789550939939808) (9566927320318889648847351867688555427294121124074518502911113131649307703125) := rfl
  have hInt19 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9566927320318889648847351867688555427294121124074518502911113131649307703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47738238639844344684574999809741765773375160667168098555597878841060984105311386938931417122780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210377925370465293689 : Int) * (1913717040344448671570375782952906898057672353761347874946864789550939939808 : Int) * (47738238639844344684574999809741765773375160667168098555597878841060984105311386938931417122780078125 : Int) = (2316320861038220813753207970474894993252973967520735758277279333540914675675194081626970702271712 : Int) * 4989923832540739906639225 * 9566927320318889648847351867688555427294121124074518502911113131649307703125 := rfl
  have hBridge23 : ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH2) = N3.frac (2316320861038220813753207970474894993252973967520735758277279333540914675675194081626970702271712) (47738238639844344684574999809741765773375160667168098555597878841060984105311386938931417122780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47738238639844344684574999809741765773375160667168098555597878841060984105311386938931417122780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47738238639844344684574999809741765773375160667168098555597878841060984105311386938931417122780078125 + (2316320861038220813753207970474894993252973967520735758277279333540914675675194081626970702271712 : Int) * 3) * (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 : Int) = (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261 : Int) * 3 * 47738238639844344684574999809741765773375160667168098555597878841060984105311386938931417122780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH2)) = N3.frac (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261) (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261 : Int) * 143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 = (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261 : Int) * 143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH2)) = q11EdgeS000G002082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 1 4 q11EdgeS000G002082P01LogH2 q11EdgeS000G002082P01LogH1 q11EdgeS000G002082P01LogH2_exact hBridge32
theorem q11EdgeS000G002082P01LogH0_exact : hsum (q11EdgeS000G002082P01LogY ^ 2) 0 6 = q11EdgeS000G002082P01LogH0 := by
  have hBridge1 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt2 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge6 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge8 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P01LogH0 = N3.frac (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068) (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P01LogH1 = N3.frac (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261) (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375) := rfl
  have hInt19 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210377925370465293689 : Int) * (47745187602427459347016259433653190458354919589070660762872710679061606849338412521176298034886893261 : Int) * (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) = (19263240372216602718277695176959103517853324166362502287302610041646285398170033391513265048218195886061943301611053309943 : Int) * 4989923832540739906639225 * 143214715919533034053724999429225297320125482001504295666793636523182952315934160816794251368340234375 := rfl
  have hBridge23 : ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH1) = N3.frac (19263240372216602718277695176959103517853324166362502287302610041646285398170033391513265048218195886061943301611053309943) (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 + (19263240372216602718277695176959103517853324166362502287302610041646285398170033391513265048218195886061943301611053309943 : Int) * 1) * (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) = (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068 : Int) * 1 * 238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH1)) = N3.frac (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068) (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068 : Int) * 238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 = (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068 : Int) * 238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P01LogY ^ 2) * q11EdgeS000G002082P01LogH1)) = q11EdgeS000G002082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 0 5 q11EdgeS000G002082P01LogH1 q11EdgeS000G002082P01LogH0 q11EdgeS000G002082P01LogH1_exact hBridge32
theorem q11EdgeS000G002082P01LogP0_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P01LogP0 := by
  have hBridge1 : q11EdgeS000G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P01LogP1_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P01LogP1 := by
  have hBridge1 : q11EdgeS000G002082P01LogP1 = N3.frac (1210377925370465293689) (4989923832540739906639225) := rfl
  have hBridge2 : q11EdgeS000G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt4 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge8 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge10 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1210377925370465293689 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 1 * 4989923832540739906639225 := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogP0 * (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210377925370465293689 : Int) * 4989923832540739906639225 = (1210377925370465293689 : Int) * 4989923832540739906639225 := rfl
  have hBridge19 : (q11EdgeS000G002082P01LogP0 * (q11EdgeS000G002082P01LogY ^ 2)) = q11EdgeS000G002082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 0 q11EdgeS000G002082P01LogP0 q11EdgeS000G002082P01LogP1 q11EdgeS000G002082P01LogP0_exact hBridge19
theorem q11EdgeS000G002082P01LogP2_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P01LogP2 := by
  have hBridge1 : q11EdgeS000G002082P01LogP2 = N3.frac (1465014722224111652056859364478077023228721) (24899339854558066118397447353652597769234308600625) := rfl
  have hBridge2 : q11EdgeS000G002082P01LogP1 = N3.frac (1210377925370465293689) (4989923832540739906639225) := rfl
  have hBridge3 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt4 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge8 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge10 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge9.trans hBridge8
  have hInt11 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24899339854558066118397447353652597769234308600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1210377925370465293689 : Int) * (1210377925370465293689 : Int) * (24899339854558066118397447353652597769234308600625 : Int) = (1465014722224111652056859364478077023228721 : Int) * 4989923832540739906639225 * 4989923832540739906639225 := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogP1 * (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (1465014722224111652056859364478077023228721) (24899339854558066118397447353652597769234308600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24899339854558066118397447353652597769234308600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24899339854558066118397447353652597769234308600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1465014722224111652056859364478077023228721 : Int) * 24899339854558066118397447353652597769234308600625 = (1465014722224111652056859364478077023228721 : Int) * 24899339854558066118397447353652597769234308600625 := rfl
  have hBridge19 : (q11EdgeS000G002082P01LogP1 * (q11EdgeS000G002082P01LogY ^ 2)) = q11EdgeS000G002082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 1 q11EdgeS000G002082P01LogP1 q11EdgeS000G002082P01LogP2 q11EdgeS000G002082P01LogP1_exact hBridge19
theorem q11EdgeS000G002082P01LogP3_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P01LogP3 := by
  have hBridge1 : q11EdgeS000G002082P01LogP3 = N3.frac (1773221480122808755712367698050164960754096822996316000284841769) (124245809354790774660355219060890330224598975637331409128715754956484515625) := rfl
  have hBridge2 : q11EdgeS000G002082P01LogP2 = N3.frac (1465014722224111652056859364478077023228721) (24899339854558066118397447353652597769234308600625) := rfl
  have hBridge3 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt4 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge8 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge10 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge9.trans hBridge8
  have hInt11 : (24899339854558066118397447353652597769234308600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124245809354790774660355219060890330224598975637331409128715754956484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1465014722224111652056859364478077023228721 : Int) * (1210377925370465293689 : Int) * (124245809354790774660355219060890330224598975637331409128715754956484515625 : Int) = (1773221480122808755712367698050164960754096822996316000284841769 : Int) * 24899339854558066118397447353652597769234308600625 * 4989923832540739906639225 := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogP2 * (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (1773221480122808755712367698050164960754096822996316000284841769) (124245809354790774660355219060890330224598975637331409128715754956484515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124245809354790774660355219060890330224598975637331409128715754956484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124245809354790774660355219060890330224598975637331409128715754956484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1773221480122808755712367698050164960754096822996316000284841769 : Int) * 124245809354790774660355219060890330224598975637331409128715754956484515625 = (1773221480122808755712367698050164960754096822996316000284841769 : Int) * 124245809354790774660355219060890330224598975637331409128715754956484515625 := rfl
  have hBridge19 : (q11EdgeS000G002082P01LogP2 * (q11EdgeS000G002082P01LogY ^ 2)) = q11EdgeS000G002082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 2 q11EdgeS000G002082P01LogP2 q11EdgeS000G002082P01LogP3 q11EdgeS000G002082P01LogP2_exact hBridge19
theorem q11EdgeS000G002082P01LogP4_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P01LogP4 := by
  have hBridge1 : q11EdgeS000G002082P01LogP4 = N3.frac (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841) (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625) := rfl
  have hBridge2 : q11EdgeS000G002082P01LogP3 = N3.frac (1773221480122808755712367698050164960754096822996316000284841769) (124245809354790774660355219060890330224598975637331409128715754956484515625) := rfl
  have hBridge3 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt4 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge8 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge10 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge9.trans hBridge8
  have hInt11 : (124245809354790774660355219060890330224598975637331409128715754956484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1773221480122808755712367698050164960754096822996316000284841769 : Int) * (1210377925370465293689 : Int) * (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 : Int) = (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841 : Int) * 124245809354790774660355219060890330224598975637331409128715754956484515625 * 4989923832540739906639225 := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogP3 * (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841) (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841 : Int) * 619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 = (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841 : Int) * 619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 := rfl
  have hBridge19 : (q11EdgeS000G002082P01LogP3 * (q11EdgeS000G002082P01LogY ^ 2)) = q11EdgeS000G002082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 3 q11EdgeS000G002082P01LogP3 q11EdgeS000G002082P01LogP4 q11EdgeS000G002082P01LogP3_exact hBridge19
theorem q11EdgeS000G002082P01LogP5_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P01LogP5 := by
  have hBridge1 : q11EdgeS000G002082P01LogP5 = N3.frac (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449) (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625) := rfl
  have hBridge2 : q11EdgeS000G002082P01LogP4 = N3.frac (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841) (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625) := rfl
  have hBridge3 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt4 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge8 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge10 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge9.trans hBridge8
  have hInt11 : (619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2146268136333391023320307132675548166772961382708036881510338245326123038607479295841 : Int) * (1210377925370465293689 : Int) * (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 : Int) = (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449 : Int) * 619977125192783697202272724801841113939937151521663617605167257676116676692355674531576845750390625 * 4989923832540739906639225 := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogP4 * (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449) (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449 : Int) * 3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 = (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449 : Int) * 3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 := rfl
  have hBridge19 : (q11EdgeS000G002082P01LogP4 * (q11EdgeS000G002082P01LogY ^ 2)) = q11EdgeS000G002082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 4 q11EdgeS000G002082P01LogP4 q11EdgeS000G002082P01LogP5 q11EdgeS000G002082P01LogP4_exact hBridge19
theorem q11EdgeS000G002082P01LogP6_exact : (q11EdgeS000G002082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P01LogP6 := by
  have hBridge1 : q11EdgeS000G002082P01LogP6 = N3.frac (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361) (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625) := rfl
  have hBridge2 : q11EdgeS000G002082P01LogP5 = N3.frac (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449) (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625) := rfl
  have hBridge3 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hInt4 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge8 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge10 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge9.trans hBridge8
  have hInt11 : (3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2597795574143944790482152354682163518160539384459895251495142480875344903708886782661959612850722981247449 : Int) * (1210377925370465293689 : Int) * (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 : Int) = (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361 : Int) * 3093638632629565337885893360207131026966154024050418140793347332653013056233548663053223220172704616652164935250574697265625 * 4989923832540739906639225 := rfl
  have hBridge15 : (q11EdgeS000G002082P01LogP5 * (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361) (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361 : Int) * 15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 = (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361 : Int) * 15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 := rfl
  have hBridge19 : (q11EdgeS000G002082P01LogP5 * (q11EdgeS000G002082P01LogY ^ 2)) = q11EdgeS000G002082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01LogY ^ 2) 5 q11EdgeS000G002082P01LogP5 q11EdgeS000G002082P01LogP6 q11EdgeS000G002082P01LogP5_exact hBridge19
def q11EdgeS000G002082P01LogPositive : QI := ⟨((389624545391 : Rat) / 274877906944), ((779249090783 : Rat) / 549755813888)⟩
theorem q11EdgeS000G002082P01LogPositive_exact : logPos q11EdgeS000G002082P01LogArgument q11EdgeS000G002082P01LogK = q11EdgeS000G002082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P01LogArgument q11EdgeS000G002082P01LogK q11EdgeS000G002082P01LogDown q11EdgeS000G002082P01LogUp q11EdgeS000G002082P01LogY q11EdgeS000G002082P01LogH0 q11EdgeS000G002082P01LogP6 q11EdgeS000G002082P01LogPositive
    q11EdgeS000G002082P01LogDown_exact q11EdgeS000G002082P01LogUp_exact q11EdgeS000G002082P01LogY_exact q11EdgeS000G002082P01LogH0_exact q11EdgeS000G002082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01LogDown = N3.frac (1134302113909) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082P01LogUp = N3.frac (567151056955) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082P01LogY = N3.frac (34790486133) (2233813741685) := rfl
  have hBridge7 : q11EdgeS000G002082P01LogH0 = N3.frac (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068) (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125) := rfl
  have hBridge8 : q11EdgeS000G002082P01LogP6 = N3.frac (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361) (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134302113909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134302113908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233813741685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233813741684 rfl
  have hInt15 : (0 : Int) * 2233813741685 ≤ (34790486133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34790486133 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G002082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34790486133 : Int) * (238229437952848747619932066431126048179911713176048559343375047224323651615381417088489701218346473678102761957595862742763068 : Int) * (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) = (8288117957570968261917663311574125578778308346415590791570317165876052141828850240722990184150196197687483645634738796770269863358536044 : Int) * 2233813741685 * 238210174712476531017213788735949089076393859851882196841087744614282005329983247055098187953298255482216700014294251689453125 := rfl
  have hBridge21 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0) = N3.frac (8288117957570968261917663311574125578778308346415590791570317165876052141828850240722990184150196197687483645634738796770269863358536044) (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8288117957570968261917663311574125578778308346415590791570317165876052141828850240722990184150196197687483645634738796770269863358536044 : Int) * (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) = (16576235915141936523835326623148251157556616692831181583140634331752104283657700481445980368300392395374967291269477593540539726717072088 : Int) * 1 * 532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) = N3.frac (16576235915141936523835326623148251157556616692831181583140634331752104283657700481445980368300392395374967291269477593540539726717072088) (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34483429958188580423096247399355516133977876873644004061000686053623686746748805455471079784615882242511903937587177173423332646993598548140515861578731689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34790486133 : Int) * (3144314417568924647137568198161033257612024079048610968336630080568576623744871903609990819934174597975101059927142833367049361 : Int) * (34483429958188580423096247399355516133977876873644004061000686053623686746748805455471079784615882242511903937587177173423332646993598548140515861578731689453125 : Int) = (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * 2233813741685 * 15437021142227014772701562623280033685239584977221647573168839892995819574039709091060640519732277663742464075890734383945299400855941130390869140625 := rfl
  have hBridge31 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) = N3.frac (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013) (34483429958188580423096247399355516133977876873644004061000686053623686746748805455471079784615882242511903937587177173423332646993598548140515861578731689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233813741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34790486133 : Int) * (34790486133 : Int) * (4989923832540739906639225 : Int) = (1210377925370465293689 : Int) * 2233813741685 * 2233813741685 := rfl
  have hBridge36 : (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) = N3.frac (1210377925370465293689) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G002082P01LogY ^ 2) = (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogY) := pow_two q11EdgeS000G002082P01LogY
  have hBridge38 : (q11EdgeS000G002082P01LogY ^ 2) = N3.frac (1210377925370465293689) (4989923832540739906639225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989923832540739906639225 - (1210377925370465293689 : Int) * 1) * (4989923832540739906639225 : Int) = (4988713454615369441345536 : Int) * 1 * 4989923832540739906639225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2)) = N3.frac (4988713454615369441345536) (4989923832540739906639225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34483429958188580423096247399355516133977876873644004061000686053623686746748805455471079784615882242511903937587177173423332646993598548140515861578731689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989923832540739906639225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34475065505380650858830381624220872169104969442190281431517672109287886639121560087539069909493269853330694206342271983072307224453823093944029387161600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988713454615369441345536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * 4989923832540739906639225 * (34475065505380650858830381624220872169104969442190281431517672109287886639121560087539069909493269853330694206342271983072307224453823093944029387161600000000000 : Int) = (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * 34483429958188580423096247399355516133977876873644004061000686053623686746748805455471079784615882242511903937587177173423332646993598548140515861578731689453125 * (4988713454615369441345536 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))) = N3.frac (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013) (34475065505380650858830381624220872169104969442190281431517672109287886639121560087539069909493269853330694206342271983072307224453823093944029387161600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34475065505380650858830381624220872169104969442190281431517672109287886639121560087539069909493269853330694206342271983072307224453823093944029387161600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * (17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 : Int) = (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * 1 * 34475065505380650858830381624220872169104969442190281431517672109287886639121560087539069909493269853330694206342271983072307224453823093944029387161600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2)))) = N3.frac (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013) (17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G002082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G002082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G002082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G002082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((567151056955 : Int) * 1099511627776 - (1134302113909 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G002082P01LogUp - q11EdgeS000G002082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134302113909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134302113909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134302113909 : Int) = (1 : Int) * 1099511627776 * (1134302113909 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G002082P01LogUp - q11EdgeS000G002082P01LogDown) / q11EdgeS000G002082P01LogDown) = N3.frac (1) (1134302113909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1327290021957155058064969692532503578510541323524325835113430376207583635606180063370254191515490889353231726944177471348283828141472189116845131405721600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16576235915141936523835326623148251157556616692831181583140634331752104283657700481445980368300392395374967291269477593540539726717072088 : Int) * 17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 - (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * 532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625) * (1327290021957155058064969692532503578510541323524325835113430376207583635606180063370254191515490889353231726944177471348283828141472189116845131405721600000000000 : Int) = (41347045568373545045383571184954339121929330894318943915092446517921394567390027258499303838156053148204730619098673657796729339620589561977075018622125744651583 : Int) * 532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 * 17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) = N3.frac (41347045568373545045383571184954339121929330894318943915092446517921394567390027258499303838156053148204730619098673657796729339620589561977075018622125744651583) (1327290021957155058064969692532503578510541323524325835113430376207583635606180063370254191515490889353231726944177471348283828141472189116845131405721600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G002082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1327290021957155058064969692532503578510541323524325835113430376207583635606180063370254191515490889353231726944177471348283828141472189116845131405721600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41347045568373545045383571184954339121929330894318943915092446517921394567390027258499303838156053148204730619098673657796729339620589561977075018622125744651583 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1327290021957155058064969692532503578510541323524325835113430376207583635606180063370254191515490889353231726944177471348283828141472189116845131405721600000000000) * (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 : Int) = (18372673032990951247540189407462600373423731537505046862589039049267638363595868144296306925634650663028704744433121462229507970045934063210357965329074469712121034690631 : Int) * 1327290021957155058064969692532503578510541323524325835113430376207583635606180063370254191515490889353231726944177471348283828141472189116845131405721600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogK : Rat) * L2.lo)) = N3.frac (18372673032990951247540189407462600373423731537505046862589039049267638363595868144296306925634650663028704744433121462229507970045934063210357965329074469712121034690631) (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16576235915141936523835326623148251157556616692831181583140634331752104283657700481445980368300392395374967291269477593540539726717072088 : Int) * 17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 + (109392227142223644507961484541463223649902940416202795726827230893971737783943924492404698261177201323653603304668864734566660492997011013 : Int) * 532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625) * (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 : Int) = (8269409113674709009080083517586848312636711392587665850306906314149097959586391730411395097154956102515312188526178989360114398905901713429239656867609456869517 : Int) * 532117161681914768804311292559825541139406728882492470015427902142226993415934990222514640587020568115513550636923835351004417807666015625 * 17237532752690325429415190812110436084552484721095140715758836054643943319560780043769534954746634926665347103171135991536153612226911546972014693580800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) = N3.frac (8269409113674709009080083517586848312636711392587665850306906314149097959586391730411395097154956102515312188526178989360114398905901713429239656867609456869517) (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134302113909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8269409113674709009080083517586848312636711392587665850306906314149097959586391730411395097154956102515312188526178989360114398905901713429239656867609456869517 : Int) * 1134302113909 + (1 : Int) * 265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000) * (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 : Int) = (8269409113908736611723454350142257518432340328027973508791913037802988361393419266009971543441576789281642820936851224903710210016348065325349281720089456869517 : Int) * 265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 * 1134302113909 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogUp - q11EdgeS000G002082P01LogDown) / q11EdgeS000G002082P01LogDown)) = N3.frac (8269409113908736611723454350142257518432340328027973508791913037802988361393419266009971543441576789281642820936851224903710210016348065325349281720089456869517) (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G002082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8269409113908736611723454350142257518432340328027973508791913037802988361393419266009971543441576789281642820936851224903710210016348065325349281720089456869517 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000) * (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 : Int) = (18372673033002378376601598397791421258056175972376979780419978515265120774824422146483472171242699402530110915025080097438768567354034704883661081015219644691903185694649 : Int) * 265458004391431011612993938506500715702108264704865167022686075241516727121236012674050838303098177870646345388835494269656765628294437823369026281144320000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogUp - q11EdgeS000G002082P01LogDown) / q11EdgeS000G002082P01LogDown)) + ((q11EdgeS000G002082P01LogK : Rat) * L2.hi)) = N3.frac (18372673033002378376601598397791421258056175972376979780419978515265120774824422146483472171242699402530110915025080097438768567354034704883661081015219644691903185694649) (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558498181564 : Int) * 12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 ≤ (18372673032990951247540189407462600373423731537505046862589039049267638363595868144296306925634650663028704744433121462229507970045934063210357965329074469712121034690631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11547116285789360629738132321383603635322072988454277154877710427656209091110132505193373842402814698032292816444861508119078591709718070979948868122208970225055386566656 rfl
  have hInt114 : (18372673032990951247540189407462600373423731537505046862589039049267638363595868144296306925634650663028704744433121462229507970045934063210357965329074469712121034690631 : Int) * 1099511627776 < ((1558498181564 : Int)+1) * 12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414700334885981734177587332254126623569932124087967328651883089995974850356469676156764746615651018307860766994371610516505667484346275864241868261791029774944613433343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogK : Rat) * L2.lo))) = N3.frac (1558498181564) 1099511627776 := root129_rdn_cert (1558498181564 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558498181566 : Int)-1) * 12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 < (18372673033002378376601598397791421258056175972376979780419978515265120774824422146483472171242699402530110915025080097438768567354034704883661081015219644691903185694649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11149560940230252286344905016709157424341448455685540105560206397840856065173053737443739709720438250187319727999134125091274649559262854861678604406829710523519282970623 rfl
  have hInt118 : (18372673033002378376601598397791421258056175972376979780419978515265120774824422146483472171242699402530110915025080097438768567354034704883661081015219644691903185694649 : Int) * 1099511627776 ≤ (1558498181566 : Int) * 12961816620675342363915719653637730258892005112542244483529593517652183941466602181350138589018465716340153583439233118635584259194064346844190736384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1812255680445090077570814636928572834550556656856704377969387119811327876293548443906398879298027466152833855440098993544309609634801491982512131977170289476480717029376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogUp - q11EdgeS000G002082P01LogDown) / q11EdgeS000G002082P01LogDown)) + ((q11EdgeS000G002082P01LogK : Rat) * L2.hi))) = N3.frac (1558498181566) 1099511627776 := root129_rup_cert (1558498181566 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G002082P01LogPositive.lo = N3.frac (389624545391) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G002082P01LogPositive.hi = N3.frac (779249090783) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558498181564 : Int) * 274877906944 = (389624545391 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogK : Rat) * L2.lo))) = q11EdgeS000G002082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558498181566 : Int) * 549755813888 = (779249090783 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P01LogY * q11EdgeS000G002082P01LogP6) / ((1 : Rat) - (q11EdgeS000G002082P01LogY ^ 2))))) + ((q11EdgeS000G002082P01LogUp - q11EdgeS000G002082P01LogDown) / q11EdgeS000G002082P01LogDown)) + ((q11EdgeS000G002082P01LogK : Rat) * L2.hi))) = q11EdgeS000G002082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G002082P01LogValue : QI := ⟨((389624545391 : Rat) / 274877906944), ((779249090783 : Rat) / 549755813888)⟩
theorem q11EdgeS000G002082P01LogValue_exact : logI q11EdgeS000G002082P01LogArgument = q11EdgeS000G002082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P01LogArgument q11EdgeS000G002082P01LogK q11EdgeS000G002082P01LogPositive q11EdgeS000G002082P01LogValue q11EdgeS000G002082P01LogK_exact q11EdgeS000G002082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01LogArgument = N3.frac (1611952107724967076300703974869413214690129) (390627872444249707729074141085966506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390627872444249707729074141085966506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390627872444249707729074141085966506249999 rfl
  have hInt7 : (0 : Int) * 390627872444249707729074141085966506250000 < (1611952107724967076300703974869413214690129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611952107724967076300703974869413214690128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P01LogPositive.lo = N3.frac (389624545391) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G002082P01LogPositive.hi = N3.frac (779249090783) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G002082P01LogValue.lo = N3.frac (389624545391) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G002082P01LogValue.hi = N3.frac (779249090783) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389624545391 : Int) * 274877906944 = (389624545391 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G002082P01LogPositive.lo = q11EdgeS000G002082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779249090783 : Int) * 549755813888 = (779249090783 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G002082P01LogPositive.hi = q11EdgeS000G002082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P01AtanMagnitude : Rat := ((1269623793116042731127 : Rat) / 2744390387500000000)
def q11EdgeS000G002082P01AtanReduced : Rat := ((2744390387500000000 : Rat) / 1269623793116042731127)
def q11EdgeS000G002082P01AtanRatio : Rat := ((2744390387500000000 : Rat) / 1269623793116042731127)
def q11EdgeS000G002082P01AtanDown : Rat := ((297084967 : Rat) / 137438953472)
def q11EdgeS000G002082P01AtanUp : Rat := ((2376679737 : Rat) / 1099511627776)
def q11EdgeS000G002082P01AtanIndex : Nat := 0
theorem q11EdgeS000G002082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P01AtanArgument = q11EdgeS000G002082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P01AtanArgument = N3.frac (1269623793116042731127) (2744390387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt5 : (0 : Int) * 2744390387500000000 ≤ (1269623793116042731127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269623793116042731127 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P01AtanMagnitude = N3.frac (1269623793116042731127) (2744390387500000000) := rfl
  have hInt8 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269623793116042731127 : Int) * 2744390387500000000 = (1269623793116042731127 : Int) * 2744390387500000000 := rfl
  have hBridge11 : q11EdgeS000G002082P01AtanArgument = q11EdgeS000G002082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P01AtanMagnitude = q11EdgeS000G002082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P01AtanMagnitude = N3.frac (1269623793116042731127) (2744390387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt5 : (1 : Int) * 2744390387500000000 < (1269623793116042731127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266879402728542731126 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2744390387500000000 * (1269623793116042731127 : Int) = (2744390387500000000 : Int) * 1 * (1269623793116042731127 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P01AtanMagnitude) = N3.frac (2744390387500000000) (1269623793116042731127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P01AtanReduced = N3.frac (2744390387500000000) (1269623793116042731127) := rfl
  have hInt14 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2744390387500000000 : Int) * 1269623793116042731127 = (2744390387500000000 : Int) * 1269623793116042731127 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P01AtanMagnitude) = q11EdgeS000G002082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P01AtanIndex_exact : atIdx q11EdgeS000G002082P01AtanReduced = q11EdgeS000G002082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P01AtanReduced = N3.frac (2744390387500000000) (1269623793116042731127) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269623793116042731127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269623793116042731126 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2744390387500000000 : Int) * 8 < (1 : Int) * 1269623793116042731127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247668670016042731126 rfl
  have hBridge13 : q11EdgeS000G002082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P01AtanIndex]
theorem q11EdgeS000G002082P01AtanRatio_exact : (q11EdgeS000G002082P01AtanReduced - (q11EdgeS000G002082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P01AtanReduced * ((q11EdgeS000G002082P01AtanIndex : Rat) / 4)) = q11EdgeS000G002082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P01AtanReduced = N3.frac (2744390387500000000) (1269623793116042731127) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2744390387500000000 : Int) * 1 - (0 : Int) * 1269623793116042731127) * (1269623793116042731127 : Int) = (2744390387500000000 : Int) * 1269623793116042731127 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P01AtanReduced - ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2744390387500000000) (1269623793116042731127) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2744390387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269623793116042731127 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P01AtanReduced * ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P01AtanReduced * ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2744390387500000000 : Int) * 1 * (1269623793116042731127 : Int) = (2744390387500000000 : Int) * 1269623793116042731127 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P01AtanReduced - ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P01AtanReduced * ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2744390387500000000) (1269623793116042731127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P01AtanRatio = N3.frac (2744390387500000000) (1269623793116042731127) := rfl
  have hInt35 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269623793116042731127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2744390387500000000 : Int) * 1269623793116042731127 = (2744390387500000000 : Int) * 1269623793116042731127 := rfl
  have hBridge38 : ((q11EdgeS000G002082P01AtanReduced - ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P01AtanReduced * ((q11EdgeS000G002082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P01AtanDown_exact : rdn q11EdgeS000G002082P01AtanRatio = q11EdgeS000G002082P01AtanDown := by
  have hBridge1 : q11EdgeS000G002082P01AtanRatio = N3.frac (2744390387500000000) (1269623793116042731127) := rfl
  have hInt2 : 0 < (1269623793116042731127 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2376679736 : Int) * 1269623793116042731127 ≤ (2744390387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770577347620362657528 rfl
  have hInt4 : (2744390387500000000 : Int) * 1099511627776 < ((2376679736 : Int)+1) * 1269623793116042731127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499046445495680073598 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P01AtanRatio) = N3.frac (2376679736) 1099511627776 := root129_rdn_cert (2376679736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2376679736 : Int) * 137438953472 = (297084967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P01AtanRatio) = q11EdgeS000G002082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P01AtanUp_exact : rup q11EdgeS000G002082P01AtanRatio = q11EdgeS000G002082P01AtanUp := by
  have hBridge1 : q11EdgeS000G002082P01AtanRatio = N3.frac (2744390387500000000) (1269623793116042731127) := rfl
  have hInt2 : 0 < (1269623793116042731127 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2376679737 : Int)-1) * 1269623793116042731127 < (2744390387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770577347620362657527 rfl
  have hInt4 : (2744390387500000000 : Int) * 1099511627776 ≤ (2376679737 : Int) * 1269623793116042731127 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499046445495680073599 rfl
  have hBridge5 : (rup q11EdgeS000G002082P01AtanRatio) = N3.frac (2376679737) 1099511627776 := root129_rup_cert (2376679737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P01AtanUp = N3.frac (2376679737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2376679737 : Int) * 1099511627776 = (2376679737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P01AtanRatio) = q11EdgeS000G002082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P01AtanH0 : Rat := ((8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G002082P01AtanH1 : Rat := ((147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G002082P01AtanH2 : Rat := ((4670795171583694674465436396798629181903711254527705019153008359350997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G002082P01AtanH3 : Rat := ((35324252022534800432708121812449922401763429215 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G002082P01AtanH4 : Rat := ((207783330910965832882823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G002082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P01AtanP1 : Rat := ((88259477617391089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G002082P01AtanP2 : Rat := ((7789735389294758620372662776605921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G002082P01AtanP3 : Rat := ((687517976236860009693862728384622280041810290037969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G002082P01AtanP4 : Rat := ((60679977435231164633746377842464283772930874660645674580160532258241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G002082P01AtanP5 : Rat := ((5355583110268581313908147558987248442942960356875961149215701625338908405692040214449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G002082P01AtanP6 : Rat := ((472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G002082P01AtanH6_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 6 0 = q11EdgeS000G002082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P01AtanH5_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 5 1 = q11EdgeS000G002082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-88259477617391089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH6)) = q11EdgeS000G002082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P01AtanDown ^ 2) 5 0 q11EdgeS000G002082P01AtanH6 q11EdgeS000G002082P01AtanH5 q11EdgeS000G002082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dcbd68fe6e453e0e : q11EdgeS000G002082P01AtanH4 = N3.frac (207783330910965832882823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanH4_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 4 2 = q11EdgeS000G002082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH4 = N3.frac (207783330910965832882823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dcbd68fe6e453e0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-88259477617391089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-88259477617391089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH5) = N3.frac (-88259477617391089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-88259477617391089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783330910965832882823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH5)) = N3.frac (207783330910965832882823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783330910965832882823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783330910965832882823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH5)) = q11EdgeS000G002082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P01AtanDown ^ 2) 4 1 q11EdgeS000G002082P01AtanH5 q11EdgeS000G002082P01AtanH4 q11EdgeS000G002082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78921032702996cc : q11EdgeS000G002082P01AtanH3 = N3.frac (35324252022534800432708121812449922401763429215) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanH3_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 3 3 = q11EdgeS000G002082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH3 = N3.frac (35324252022534800432708121812449922401763429215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78921032702996cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P01AtanH4 = N3.frac (207783330910965832882823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dcbd68fe6e453e0e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-88259477617391089 : Int) * (207783330910965832882823 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-18338848243803354922275917868889101364247 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH4) = N3.frac (-18338848243803354922275917868889101364247) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-18338848243803354922275917868889101364247 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324252022534800432708121812449922401763429215 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH4)) = N3.frac (35324252022534800432708121812449922401763429215) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324252022534800432708121812449922401763429215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324252022534800432708121812449922401763429215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH4)) = q11EdgeS000G002082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P01AtanDown ^ 2) 3 2 q11EdgeS000G002082P01AtanH4 q11EdgeS000G002082P01AtanH3 q11EdgeS000G002082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b37ee055a1147b92 : q11EdgeS000G002082P01AtanH2 = N3.frac (4670795171583694674465436396798629181903711254527705019153008359350997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanH2_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 2 4 = q11EdgeS000G002082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH2 = N3.frac (4670795171583694674465436396798629181903711254527705019153008359350997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b37ee055a1147b92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P01AtanH3 = N3.frac (35324252022534800432708121812449922401763429215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78921032702996cc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-88259477617391089 : Int) * (35324252022534800432708121812449922401763429215 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3117700030733992124793405504366460784803335489832639638423265135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH3) = N3.frac (-3117700030733992124793405504366460784803335489832639638423265135) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3117700030733992124793405504366460784803335489832639638423265135 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670795171583694674465436396798629181903711254527705019153008359350997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH3)) = N3.frac (4670795171583694674465436396798629181903711254527705019153008359350997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670795171583694674465436396798629181903711254527705019153008359350997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670795171583694674465436396798629181903711254527705019153008359350997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH3)) = q11EdgeS000G002082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P01AtanDown ^ 2) 2 3 q11EdgeS000G002082P01AtanH3 q11EdgeS000G002082P01AtanH2 q11EdgeS000G002082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b645bfaa31973e13 : q11EdgeS000G002082P01AtanH1 = N3.frac (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanH1_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 1 5 = q11EdgeS000G002082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH1 = N3.frac (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b645bfaa31973e13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P01AtanH2 = N3.frac (4670795171583694674465436396798629181903711254527705019153008359350997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b37ee055a1147b92
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-88259477617391089 : Int) * (4670795171583694674465436396798629181903711254527705019153008359350997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-412241941901809471176003780669927755791501204006340511575135483218588743254384371065733 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH2) = N3.frac (-412241941901809471176003780669927755791501204006340511575135483218588743254384371065733) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-412241941901809471176003780669927755791501204006340511575135483218588743254384371065733 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH2)) = N3.frac (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH2)) = q11EdgeS000G002082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P01AtanDown ^ 2) 1 4 q11EdgeS000G002082P01AtanH2 q11EdgeS000G002082P01AtanH1 q11EdgeS000G002082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a8c72d3ee3ab83d : q11EdgeS000G002082P01AtanH0 = N3.frac (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanH0_exact : hsum (-q11EdgeS000G002082P01AtanDown ^ 2) 0 6 = q11EdgeS000G002082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge8 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (-88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P01AtanH0 = N3.frac (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5a8c72d3ee3ab83d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P01AtanH1 = N3.frac (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b645bfaa31973e13
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-88259477617391089 : Int) * (147048122299703812543032247128271316073147083166555766752284813552286181487922614093242932347 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-12978390458790096111973387329070516687358205822219197198264079413590404809659055764822633505646604062267655883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH1) = N3.frac (-12978390458790096111973387329070516687358205822219197198264079413590404809659055764822633505646604062267655883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-12978390458790096111973387329070516687358205822219197198264079413590404809659055764822633505646604062267655883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH1)) = N3.frac (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P01AtanDown ^ 2)) * q11EdgeS000G002082P01AtanH1)) = q11EdgeS000G002082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P01AtanDown ^ 2) 0 5 q11EdgeS000G002082P01AtanH1 q11EdgeS000G002082P01AtanH0 q11EdgeS000G002082P01AtanH1_exact hBridge33
theorem q11EdgeS000G002082P01AtanP0_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a10c12def3e252b : q11EdgeS000G002082P01AtanP1 = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanP1_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP1 = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4a10c12def3e252b
  have hBridge2 : q11EdgeS000G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge10 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (88259477617391089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01AtanP0 * (q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88259477617391089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (88259477617391089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P01AtanP0 * (q11EdgeS000G002082P01AtanDown ^ 2)) = q11EdgeS000G002082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01AtanDown ^ 2) 0 q11EdgeS000G002082P01AtanP0 q11EdgeS000G002082P01AtanP1 q11EdgeS000G002082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_92e1b096e84cd955 : q11EdgeS000G002082P01AtanP2 = N3.frac (7789735389294758620372662776605921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanP2_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP2 = N3.frac (7789735389294758620372662776605921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_92e1b096e84cd955
  have hBridge2 : q11EdgeS000G002082P01AtanP1 = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4a10c12def3e252b
  have hBridge3 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge10 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88259477617391089 : Int) * (88259477617391089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7789735389294758620372662776605921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01AtanP1 * (q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (7789735389294758620372662776605921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7789735389294758620372662776605921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7789735389294758620372662776605921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P01AtanP1 * (q11EdgeS000G002082P01AtanDown ^ 2)) = q11EdgeS000G002082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01AtanDown ^ 2) 1 q11EdgeS000G002082P01AtanP1 q11EdgeS000G002082P01AtanP2 q11EdgeS000G002082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0544dda40164344c : q11EdgeS000G002082P01AtanP3 = N3.frac (687517976236860009693862728384622280041810290037969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanP3_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP3 = N3.frac (687517976236860009693862728384622280041810290037969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0544dda40164344c
  have hBridge2 : q11EdgeS000G002082P01AtanP2 = N3.frac (7789735389294758620372662776605921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_92e1b096e84cd955
  have hBridge3 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge10 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7789735389294758620372662776605921 : Int) * (88259477617391089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (687517976236860009693862728384622280041810290037969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01AtanP2 * (q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (687517976236860009693862728384622280041810290037969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (687517976236860009693862728384622280041810290037969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (687517976236860009693862728384622280041810290037969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P01AtanP2 * (q11EdgeS000G002082P01AtanDown ^ 2)) = q11EdgeS000G002082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01AtanDown ^ 2) 2 q11EdgeS000G002082P01AtanP2 q11EdgeS000G002082P01AtanP3 q11EdgeS000G002082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5b7c93949c95108 : q11EdgeS000G002082P01AtanP4 = N3.frac (60679977435231164633746377842464283772930874660645674580160532258241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanP4_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP4 = N3.frac (60679977435231164633746377842464283772930874660645674580160532258241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d5b7c93949c95108
  have hBridge2 : q11EdgeS000G002082P01AtanP3 = N3.frac (687517976236860009693862728384622280041810290037969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0544dda40164344c
  have hBridge3 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge10 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (687517976236860009693862728384622280041810290037969 : Int) * (88259477617391089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (60679977435231164633746377842464283772930874660645674580160532258241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01AtanP3 * (q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (60679977435231164633746377842464283772930874660645674580160532258241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60679977435231164633746377842464283772930874660645674580160532258241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (60679977435231164633746377842464283772930874660645674580160532258241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P01AtanP3 * (q11EdgeS000G002082P01AtanDown ^ 2)) = q11EdgeS000G002082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01AtanDown ^ 2) 3 q11EdgeS000G002082P01AtanP3 q11EdgeS000G002082P01AtanP4 q11EdgeS000G002082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_59b1a725bfa333a1 : q11EdgeS000G002082P01AtanP5 = N3.frac (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanP5_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP5 = N3.frac (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_59b1a725bfa333a1
  have hBridge2 : q11EdgeS000G002082P01AtanP4 = N3.frac (60679977435231164633746377842464283772930874660645674580160532258241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d5b7c93949c95108
  have hBridge3 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge10 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60679977435231164633746377842464283772930874660645674580160532258241 : Int) * (88259477617391089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01AtanP4 * (q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P01AtanP4 * (q11EdgeS000G002082P01AtanDown ^ 2)) = q11EdgeS000G002082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01AtanDown ^ 2) 4 q11EdgeS000G002082P01AtanP4 q11EdgeS000G002082P01AtanP5 q11EdgeS000G002082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72004e9b1425f42e : q11EdgeS000G002082P01AtanP6 = N3.frac (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanP6_exact : (q11EdgeS000G002082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P01AtanP6 = N3.frac (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_72004e9b1425f42e
  have hBridge2 : q11EdgeS000G002082P01AtanP5 = N3.frac (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_59b1a725bfa333a1
  have hBridge3 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (297084967 : Int) * (297084967 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88259477617391089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P01AtanDown ^ 2) = (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanDown) := pow_two q11EdgeS000G002082P01AtanDown
  have hBridge10 : (q11EdgeS000G002082P01AtanDown ^ 2) = N3.frac (88259477617391089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5355583110268581313908147558987248442942960356875961149215701625338908405692040214449 : Int) * (88259477617391089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P01AtanP5 * (q11EdgeS000G002082P01AtanDown ^ 2)) = N3.frac (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P01AtanP5 * (q11EdgeS000G002082P01AtanDown ^ 2)) = q11EdgeS000G002082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P01AtanDown ^ 2) 5 q11EdgeS000G002082P01AtanP5 q11EdgeS000G002082P01AtanP6 q11EdgeS000G002082P01AtanP5_exact hBridge19
def q11EdgeS000G002082P01AtanSeries : QI := ⟨((607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Rat) / (45045 * 2 ^ 481)), ((607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G002082P01AtanShifted : QI := ⟨((607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Rat) / (45045 * 2 ^ 481)), ((607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G002082P01AtanPositive : QI := ⟨((8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G002082P01AtanValue : QI := ⟨((1724732150143 : Rat) / 1099511627776), ((1724732150145 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0606fc205974cec7 : q11EdgeS000G002082P01AtanSeries.lo = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33dcb4967c390049 : q11EdgeS000G002082P01AtanSeries.hi = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanSeries_exact : atser q11EdgeS000G002082P01AtanRatio = q11EdgeS000G002082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P01AtanRatio q11EdgeS000G002082P01AtanDown q11EdgeS000G002082P01AtanUp q11EdgeS000G002082P01AtanH0 q11EdgeS000G002082P01AtanP6 q11EdgeS000G002082P01AtanSeries
    q11EdgeS000G002082P01AtanDown_exact q11EdgeS000G002082P01AtanUp_exact q11EdgeS000G002082P01AtanH0_exact q11EdgeS000G002082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01AtanDown = N3.frac (297084967) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G002082P01AtanUp = N3.frac (2376679737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P01AtanH0 = N3.frac (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5a8c72d3ee3ab83d
  have hBridge7 : q11EdgeS000G002082P01AtanP6 = N3.frac (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_72004e9b1425f42e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (297084967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297084967 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (297084967 : Int) * (8332991872104345315772227500916724996536614434528722013251583269472309184145839435704393415475395274745728136788277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (2475606615335387648692796786626337715344155213573689039859020178308933081385763631943538339591525094509790576908716758531859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanH0) = N3.frac (2475606615335387648692796786626337715344155213573689039859020178308933081385763631943538339591525094509790576908716758531859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (297084967 : Int) * (472680967648827604976232429473843264659039075231714344517575077476435526004341947051699089803461644961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) = N3.frac (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) / (13 : Rat)) = N3.frac (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2475606615335387648692796786626337715344155213573689039859020178308933081385763631943538339591525094509790576908716758531859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanH0) - ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) / (13 : Rat))) = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2475606615335387648692796786626337715344155213573689039859020178308933081385763631943538339591525094509790576908716758531859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (140426409675480016613053047094566553644402889916924373394430422812109291520627569196569771388191439279004401287 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (607917528661570465763579914367918891317103006670767751795130058129697401704592896031430091235312072731893740143258658184869242207384975216765784383 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanH0) + ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) / (13 : Rat))) = N3.frac (607917528661570465763579914367918891317103006670767751795130058129697401704592896031430091235312072731893740143258658184869242207384975216765784383) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2376679737 : Int) * 137438953472 - (297084967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G002082P01AtanUp - q11EdgeS000G002082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((607917528661570465763579914367918891317103006670767751795130058129697401704592896031430091235312072731893740143258658184869242207384975216765784383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanH0) + ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P01AtanUp - q11EdgeS000G002082P01AtanDown)) = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P01AtanSeries.lo = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0606fc205974cec7
  have hBridge52 : q11EdgeS000G002082P01AtanSeries.hi = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_33dcb4967c390049
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanH0) - ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) / (13 : Rat))) = q11EdgeS000G002082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanH0) + ((q11EdgeS000G002082P01AtanDown * q11EdgeS000G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P01AtanUp - q11EdgeS000G002082P01AtanDown)) = q11EdgeS000G002082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a30747a6dd1df0f7 : q11EdgeS000G002082P01AtanShifted.lo = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5edee292aab8c69f : q11EdgeS000G002082P01AtanShifted.hi = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanShifted_exact : atanS q11EdgeS000G002082P01AtanReduced = q11EdgeS000G002082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P01AtanReduced q11EdgeS000G002082P01AtanRatio q11EdgeS000G002082P01AtanIndex q11EdgeS000G002082P01AtanSeries q11EdgeS000G002082P01AtanShifted
    q11EdgeS000G002082P01AtanIndex_exact q11EdgeS000G002082P01AtanRatio_exact q11EdgeS000G002082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01AtanSeries.lo = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0606fc205974cec7
  have hBridge5 : q11EdgeS000G002082P01AtanSeries.hi = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_33dcb4967c390049
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P01AtanSeries.lo) = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P01AtanSeries.hi) = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P01AtanShifted.lo = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a30747a6dd1df0f7
  have hBridge17 : q11EdgeS000G002082P01AtanShifted.hi = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5edee292aab8c69f
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P01AtanSeries.lo) = q11EdgeS000G002082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P01AtanSeries.hi) = q11EdgeS000G002082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2b389e091ead2de3 : q11EdgeS000G002082P01AtanPositive.lo = N3.frac (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8597da3e82345ed7 : q11EdgeS000G002082P01AtanPositive.hi = N3.frac (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P01AtanPositive_exact : atanP q11EdgeS000G002082P01AtanMagnitude = q11EdgeS000G002082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P01AtanMagnitude q11EdgeS000G002082P01AtanReduced q11EdgeS000G002082P01AtanShifted q11EdgeS000G002082P01AtanPositive
    q11EdgeS000G002082P01AtanReduced_exact q11EdgeS000G002082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01AtanMagnitude = N3.frac (1269623793116042731127) (2744390387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt7 : (1 : Int) * 2744390387500000000 < (1269623793116042731127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266879402728542731126 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P01AtanShifted.lo = N3.frac (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a30747a6dd1df0f7
  have hBridge24 : q11EdgeS000G002082P01AtanShifted.hi = N3.frac (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5edee292aab8c69f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (607917528917355234012764386124124289178940227373578494702631948952976511252185839258523915112095478039717801164231687761074398340322991860210684223 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P01AtanShifted.hi) = N3.frac (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (607917528661570465763579914367917918162083955594252623337513692783480645992565771745522467832481984814503502194204125956353522040710771716264865473 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P01AtanShifted.lo) = N3.frac (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P01AtanPositive.lo = N3.frac (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b389e091ead2de3
  have hBridge46 : q11EdgeS000G002082P01AtanPositive.hi = N3.frac (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8597da3e82345ed7
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P01AtanShifted.hi) = q11EdgeS000G002082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P01AtanShifted.lo) = q11EdgeS000G002082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P01AtanValue_exact : atanI q11EdgeS000G002082P01AtanArgument = q11EdgeS000G002082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P01AtanArgument q11EdgeS000G002082P01AtanMagnitude q11EdgeS000G002082P01AtanPositive q11EdgeS000G002082P01AtanValue
    q11EdgeS000G002082P01AtanMagnitude_exact q11EdgeS000G002082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01AtanArgument = N3.frac (1269623793116042731127) (2744390387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt7 : (0 : Int) * 2744390387500000000 ≤ (1269623793116042731127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269623793116042731127 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P01AtanPositive.lo = N3.frac (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b389e091ead2de3
  have hBridge10 : q11EdgeS000G002082P01AtanPositive.hi = N3.frac (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8597da3e82345ed7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724732150143 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2261809719251243762645667933985167085149276489947159492900103697524195843971121619506207982955893381976038811724914385143571494143829779294026297393967892858404864 rfl
  have hInt13 : (8414463297202162610439685597673150903355027546254496950752479088531745706594506573921276376153130811903839665080949571019642971093717995002030205089840500202075389 : Int) * 1099511627776 < ((1724732150143 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3102385663781893370479028691382309425564133061152374560538110613935340516774741049802232737125245070206517497493063570801460780654507806598530502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P01AtanPositive.lo) = N3.frac (1724732150143) 1099511627776 := root129_rdn_cert (1724732150143 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724732150145 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2261809748741219749182030449473938193901275799018358443887566002729058856653588433660840293260581366693465467218214518238571566060693074455351003411404597911093247 rfl
  have hInt17 : (8414463297207041317746650016203539641446357058735035464580557821776316097680400725989915180532231171187447265924283340249792524724990307803910094757251072408881923 : Int) * 1099511627776 ≤ (1724732150145 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3102385634291917383942666175893538316812133752081175609550648308730477504092274235647600426820557085489090841999763437706460708737644511437205796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G002082P01AtanPositive.hi) = N3.frac (1724732150145) 1099511627776 := root129_rup_cert (1724732150145 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P01AtanValue.lo = N3.frac (1724732150143) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082P01AtanValue.hi = N3.frac (1724732150145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724732150143 : Int) * 1099511627776 = (1724732150143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P01AtanPositive.lo) = q11EdgeS000G002082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724732150145 : Int) * 1099511627776 = (1724732150145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P01AtanPositive.hi) = q11EdgeS000G002082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P01 : EV := ⟨⟨((-321502496867 : Rat) / 549755813888), ((-643004993731 : Rat) / 1099511627776)⟩, ⟨((389624545391 : Rat) / 549755813888), ((779249090783 : Rat) / 1099511627776)⟩, ⟨((1724732150143 : Rat) / 1099511627776), ((1724732150145 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082P01AtU_exact : edge q11EdgeS000G002082P01U q11EdgeS000G002082Y = q11EdgeS000G002082P01 := by
  refine q11Edge082_exact q11EdgeS000G002082P01U q11EdgeS000G002082Y q11EdgeS000G002082P01LogArgument q11EdgeS000G002082P01AtanArgument q11EdgeS000G002082P01LogValue q11EdgeS000G002082P01AtanValue q11EdgeS000G002082P01
    q11EdgeS000G002082P01LogArgument_exact q11EdgeS000G002082P01AtanArgument_exact q11EdgeS000G002082P01LogValue_exact q11EdgeS000G002082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P01U = N3.frac (1269623793116042731127) (625002297951175302500) := rfl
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
  have hInt17 : 0 < (625002297951175302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625002297951175302499 rfl
  have hInt18 : (0 : Int) * 625002297951175302500 ≤ (1269623793116042731127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269623793116042731127 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P01LogValue.lo = N3.frac (389624545391) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G002082P01LogValue.hi = N3.frac (779249090783) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389624545391 : Int) * (549755813888 : Int) = (389624545391 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) = N3.frac (389624545391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779249090783 : Int) * (1099511627776 : Int) = (779249090783 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) = N3.frac (779249090783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P01AtanValue.lo = N3.frac (1724732150143) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082P01AtanValue.hi = N3.frac (1724732150145) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389624545391 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160131268497 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160131268497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269623793116042731127 : Int) * (-160131268497 : Int) * (343598646992018653312052101120000 : Int) = (-203306468505644618856222816406119 : Int) * 625002297951175302500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) - (1 : Rat))) = N3.frac (-203306468505644618856222816406119) (343598646992018653312052101120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1724732150143 : Int) * (4294983087400233166400651264 : Int) = (29583364586654099690078125 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.lo) = N3.frac (29583364586654099690078125) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203306468505644618856222816406119 : Int) * 4294983087400233166400651264 + (29583364586654099690078125 : Int) * 343598646992018653312052101120000) * (343598646992018653312052101120000 : Int) = (-200939799338712290881016566406119 : Int) * 343598646992018653312052101120000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.lo)) = N3.frac (-200939799338712290881016566406119) (343598646992018653312052101120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779249090783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320262536993 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320262536993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269623793116042731127 : Int) * (-320262536993 : Int) * (687197293984037306624104202240000 : Int) = (-406612937010019613919329590081111 : Int) * 625002297951175302500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) - (1 : Rat))) = N3.frac (-406612937010019613919329590081111) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1724732150145 : Int) * (4294983087400233166400651264 : Int) = (29583364586688404569921875 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.hi) = N3.frac (29583364586688404569921875) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-406612937010019613919329590081111 : Int) * 4294983087400233166400651264 + (29583364586688404569921875 : Int) * 687197293984037306624104202240000) * (687197293984037306624104202240000 : Int) = (-401879598676149469188142090081111 : Int) * 687197293984037306624104202240000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.hi)) = N3.frac (-401879598676149469188142090081111) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343598646992018653312052101120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-643004993734 : Int) * 343598646992018653312052101120000 ≤ (-200939799338712290881016566406119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223472802602653560532834405318656 rfl
  have hInt80 : (-200939799338712290881016566406119 : Int) * 1099511627776 < ((-643004993734 : Int)+1) * 343598646992018653312052101120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120125844389365092779217695801343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.lo))) = N3.frac (-643004993734) 1099511627776 := root129_rdn_cert (-643004993734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687197293984037306624104202240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-643004993731 : Int)-1) * 687197293984037306624104202240000 < (-401879598676149469188142090081111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474552118953817979184880879140863 rfl
  have hInt84 : (-401879598676149469188142090081111 : Int) * 1099511627776 ≤ (-643004993731 : Int) * 687197293984037306624104202240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212645175030219327439223323099136 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.hi))) = N3.frac (-643004993731) 1099511627776 := root129_rup_cert (-643004993731 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P01.g.lo = N3.frac (-321502496867) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-643004993734 : Int) * 549755813888 = (-321502496867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.lo))) = q11EdgeS000G002082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P01.g.hi = N3.frac (-643004993731) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-643004993731 : Int) * 1099511627776 = (-643004993731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P01AtanValue.hi))) = q11EdgeS000G002082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P01.l.lo = N3.frac (389624545391) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389624545391 : Int) * 549755813888 = (389624545391 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.lo) = q11EdgeS000G002082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P01.l.hi = N3.frac (779249090783) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779249090783 : Int) * 1099511627776 = (779249090783 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P01LogValue.hi) = q11EdgeS000G002082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P01.a.lo = N3.frac (1724732150143) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724732150143 : Int) * 1099511627776 = (1724732150143 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082P01AtanValue.lo = q11EdgeS000G002082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P01.a.hi = N3.frac (1724732150145) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724732150145 : Int) * 1099511627776 = (1724732150145 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082P01AtanValue.hi = q11EdgeS000G002082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P01_exact : edge (q11EdgeS000G002082X - pinnedEdge 1) q11EdgeS000G002082Y = q11EdgeS000G002082P01 := by
  rw [q11EdgeS000G002082P01U_exact]
  exact q11EdgeS000G002082P01AtU_exact

end Li2Lean.P0.Q11Data
end
