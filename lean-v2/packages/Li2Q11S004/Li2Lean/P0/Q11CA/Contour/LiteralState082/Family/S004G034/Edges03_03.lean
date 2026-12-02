/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082P03U : Rat := ((76271622213671836791 : Rat) / 66509775266161201250)
def q11EdgeS004G034082P03LogArgument : Rat := ((10146305978768876954949593841639741177681 : Rat) / 4423550205955268288576222550843001562500)
def q11EdgeS004G034082P03AtanArgument : Rat := ((25423874071223945597 : Rat) / 21931574457500000000)
theorem q11EdgeS004G034082P03U_exact : q11EdgeS004G034082X - pinnedEdge 3 = q11EdgeS004G034082P03U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (20 : Int) * 266039101064644805000) * (66509775266161201250 : Int) = (76271622213671836791 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 3) = N3.frac (76271622213671836791) (66509775266161201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P03U = N3.frac (76271622213671836791) (66509775266161201250) := rfl
  have hInt9 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76271622213671836791 : Int) * 66509775266161201250 = (76271622213671836791 : Int) * 66509775266161201250 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 3) = q11EdgeS004G034082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P03LogArgument_exact : q11EdgeS004G034082P03U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P03LogArgument := by
  have hBridge1 : q11EdgeS004G034082P03U = N3.frac (76271622213671836791) (66509775266161201250) := rfl
  have hInt2 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76271622213671836791 : Int) * (76271622213671836791 : Int) * (4423550205955268288576222550843001562500 : Int) = (5817360355105079181193343841639741177681 : Int) * 66509775266161201250 * 66509775266161201250 := rfl
  have hBridge6 : (q11EdgeS004G034082P03U * q11EdgeS004G034082P03U) = N3.frac (5817360355105079181193343841639741177681) (4423550205955268288576222550843001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03U ^ 2) = (q11EdgeS004G034082P03U * q11EdgeS004G034082P03U) := pow_two q11EdgeS004G034082P03U
  have hBridge8 : (q11EdgeS004G034082P03U ^ 2) = N3.frac (5817360355105079181193343841639741177681) (4423550205955268288576222550843001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5817360355105079181193343841639741177681 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 4423550205955268288576222550843001562500) * (4423550205955268288576222550843001562500 : Int) = (10146305978768876954949593841639741177681 : Int) * 4423550205955268288576222550843001562500 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P03U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (10146305978768876954949593841639741177681) (4423550205955268288576222550843001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P03LogArgument = N3.frac (10146305978768876954949593841639741177681) (4423550205955268288576222550843001562500) := rfl
  have hInt23 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10146305978768876954949593841639741177681 : Int) * 4423550205955268288576222550843001562500 = (10146305978768876954949593841639741177681 : Int) * 4423550205955268288576222550843001562500 := rfl
  have hBridge26 : ((q11EdgeS004G034082P03U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P03AtanArgument_exact : q11EdgeS004G034082P03U / q11EdgeS004G034082Y = q11EdgeS004G034082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P03U = N3.frac (76271622213671836791) (66509775266161201250) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21931574457500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76271622213671836791 : Int) * 53207820212928961 * (21931574457500000000 : Int) = (25423874071223945597 : Int) * 66509775266161201250 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P03U / q11EdgeS004G034082Y) = N3.frac (25423874071223945597) (21931574457500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P03AtanArgument = N3.frac (25423874071223945597) (21931574457500000000) := rfl
  have hInt10 : (21931574457500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21931574457500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25423874071223945597 : Int) * 21931574457500000000 = (25423874071223945597 : Int) * 21931574457500000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P03U / q11EdgeS004G034082Y) = q11EdgeS004G034082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P03LogK : Int := 1
def q11EdgeS004G034082P03LogDown : Rat := ((630488006421 : Rat) / 549755813888)
def q11EdgeS004G034082P03LogUp : Rat := ((1260976012843 : Rat) / 1099511627776)
def q11EdgeS004G034082P03LogY : Rat := ((80732192533 : Rat) / 1180243820309)
theorem q11EdgeS004G034082P03LogK_exact : logRed q11EdgeS004G034082P03LogArgument = q11EdgeS004G034082P03LogK := by
  have hBridge1 : q11EdgeS004G034082P03LogArgument = N3.frac (10146305978768876954949593841639741177681) (4423550205955268288576222550843001562500) := rfl
  have hInt2 : (4423550205955268288576222550843001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-973811323874246112604303215982609117279 : Int) * 10146305978768876954949593841639741177681 + (2233632986535614503690456638528772279876 : Int) * 4423550205955268288576222550843001562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P03LogArgument.num = (10146305978768876954949593841639741177681 : Int) ∧ q11EdgeS004G034082P03LogArgument.den = (4423550205955268288576222550843001562500 : Nat) := N3.canonical hInt2 (-973811323874246112604303215982609117279) (2233632986535614503690456638528772279876) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 10146305978768876954949593841639741177681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10146305978768876954949593841639741177681 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10146305978768876954949593841639741177681 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 4423550205955268288576222550843001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4423550205955268288576222550843001562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4423550205955268288576222550843001562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8847100411910536577152445101686003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10146305978768876954949593841639741177681 : Int) * 1 * (8847100411910536577152445101686003125000 : Int) = (10146305978768876954949593841639741177681 : Int) * 4423550205955268288576222550843001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P03LogArgument / pow2z (1 : Int)) = N3.frac (10146305978768876954949593841639741177681) (8847100411910536577152445101686003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8847100411910536577152445101686003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8847100411910536577152445101686003124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (10146305978768876954949593841639741177681 : Int) * 3 ≤ (4 : Int) * 8847100411910536577152445101686003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4949483711335515443760998881824788966957 rfl
  have hBridge42 : (q11EdgeS004G034082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8847100411910536577152445101686003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8847100411910536577152445101686003124999 rfl
  have hInt45 : (2 : Int) * 8847100411910536577152445101686003125000 ≤ (10146305978768876954949593841639741177681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12744717112485557710543891321547217283043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10146305978768876954949593841639741177681 : Int) - (Nat.log2 4423550205955268288576222550843001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G034082P03LogDown_exact : rdn (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK) = q11EdgeS004G034082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogArgument = N3.frac (10146305978768876954949593841639741177681) (4423550205955268288576222550843001562500) := rfl
  have hInt10 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8847100411910536577152445101686003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10146305978768876954949593841639741177681 : Int) * 1 * (8847100411910536577152445101686003125000 : Int) = (10146305978768876954949593841639741177681 : Int) * 4423550205955268288576222550843001562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK) = N3.frac (10146305978768876954949593841639741177681) (8847100411910536577152445101686003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8847100411910536577152445101686003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1260976012842 : Int) * 8847100411910536577152445101686003125000 ≤ (10146305978768876954949593841639741177681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5764536557589806516067518841719419617456 rfl
  have hInt18 : (10146305978768876954949593841639741177681 : Int) * 1099511627776 < ((1260976012842 : Int)+1) * 8847100411910536577152445101686003125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3082563854320730061084926259966583507543 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK)) = N3.frac (1260976012842) 1099511627776 := root129_rdn_cert (1260976012842 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P03LogDown = N3.frac (630488006421) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1260976012842 : Int) * 549755813888 = (630488006421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK)) = q11EdgeS004G034082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P03LogUp_exact : rup (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK) = q11EdgeS004G034082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogArgument = N3.frac (10146305978768876954949593841639741177681) (4423550205955268288576222550843001562500) := rfl
  have hInt10 : (4423550205955268288576222550843001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8847100411910536577152445101686003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10146305978768876954949593841639741177681 : Int) * 1 * (8847100411910536577152445101686003125000 : Int) = (10146305978768876954949593841639741177681 : Int) * 4423550205955268288576222550843001562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK) = N3.frac (10146305978768876954949593841639741177681) (8847100411910536577152445101686003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8847100411910536577152445101686003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1260976012843 : Int)-1) * 8847100411910536577152445101686003125000 < (10146305978768876954949593841639741177681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5764536557589806516067518841719419617455 rfl
  have hInt18 : (10146305978768876954949593841639741177681 : Int) * 1099511627776 ≤ (1260976012843 : Int) * 8847100411910536577152445101686003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3082563854320730061084926259966583507544 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK)) = N3.frac (1260976012843) 1099511627776 := root129_rup_cert (1260976012843 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P03LogUp = N3.frac (1260976012843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1260976012843 : Int) * 1099511627776 = (1260976012843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P03LogArgument / pow2z q11EdgeS004G034082P03LogK)) = q11EdgeS004G034082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P03LogY_exact : logCoordinate q11EdgeS004G034082P03LogDown = q11EdgeS004G034082P03LogY := by
  have hBridge1 : q11EdgeS004G034082P03LogDown = N3.frac (630488006421) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((630488006421 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (80732192533 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P03LogDown - (1 : Rat)) = N3.frac (80732192533) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((630488006421 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1180243820309 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P03LogDown + (1 : Rat)) = N3.frac (1180243820309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80732192533 : Int) * 549755813888 * (1180243820309 : Int) = (80732192533 : Int) * 549755813888 * (1180243820309 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P03LogDown - (1 : Rat)) / (q11EdgeS004G034082P03LogDown + (1 : Rat))) = N3.frac (80732192533) (1180243820309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P03LogDown = ((q11EdgeS004G034082P03LogDown - (1 : Rat)) / (q11EdgeS004G034082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P03LogDown = N3.frac (80732192533) (1180243820309) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt23 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80732192533 : Int) * 1180243820309 = (80732192533 : Int) * 1180243820309 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P03LogDown = q11EdgeS004G034082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P03LogH0 : Rat := ((18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308 : Rat) / 18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465)
def q11EdgeS004G034082P03LogH1 : Rat := ((4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987 : Rat) / 13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265)
def q11EdgeS004G034082P03LogH2 : Rat := ((1879394598447076248954734952143900964270741084852039400071174870750977070688 : Rat) / 9365557831856023730590974997217166643023288187479525485660145546071020006065)
def q11EdgeS004G034082P03LogH3 : Rat := ((192799444388432548624125668490169017156751805461055 : Rat) / 1344683807777358672593385399710449824801181764763173)
def q11EdgeS004G034082P03LogH4 : Rat := ((15381389411354082318015092 : Rat) / 137904572062380725004692619)
def q11EdgeS004G034082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P03LogP1 : Rat := ((6517686911185380956089 : Rat) / 1392975475377583080855481)
def q11EdgeS004G034082P03LogP2 : Rat := ((42480242672237231983134248201038471746175921 : Rat) / 1940380675003403567955823087605266702454807741361)
def q11EdgeS004G034082P03LogP3 : Rat := ((276872921648819297984816736577390060361842854780047536564570132969 : Rat) / 2702902693176341624990180374377248670425191396097987153148671153267249641)
def q11EdgeS004G034082P03LogP4 : Rat := ((1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241 : Rat) / 3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321)
def q11EdgeS004G034082P03LogP5 : Rat := ((11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449 : Rat) / 5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401)
def q11EdgeS004G034082P03LogP6 : Rat := ((76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961 : Rat) / 7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881)
theorem q11EdgeS004G034082P03LogH6_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 6 0 = q11EdgeS004G034082P03LogH6 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P03LogH5_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 5 1 = q11EdgeS004G034082P03LogH5 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517686911185380956089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1392975475377583080855481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH6)) = q11EdgeS004G034082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 5 0 q11EdgeS004G034082P03LogH6 q11EdgeS004G034082P03LogH5 q11EdgeS004G034082P03LogH6_exact hBridge32
theorem q11EdgeS004G034082P03LogH4_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 4 2 = q11EdgeS004G034082P03LogH4 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH4 = N3.frac (15381389411354082318015092) (137904572062380725004692619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15322730229153413889410291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517686911185380956089 : Int) * (1 : Int) * (15322730229153413889410291 : Int) = (6517686911185380956089 : Int) * 1392975475377583080855481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH5) = N3.frac (6517686911185380956089) (15322730229153413889410291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15322730229153413889410291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137904572062380725004692619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15322730229153413889410291 + (6517686911185380956089 : Int) * 9) * (137904572062380725004692619 : Int) = (15381389411354082318015092 : Int) * 9 * 15322730229153413889410291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH5)) = N3.frac (15381389411354082318015092) (137904572062380725004692619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137904572062380725004692619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137904572062380725004692619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15381389411354082318015092 : Int) * 137904572062380725004692619 = (15381389411354082318015092 : Int) * 137904572062380725004692619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH5)) = q11EdgeS004G034082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 4 1 q11EdgeS004G034082P03LogH5 q11EdgeS004G034082P03LogH4 q11EdgeS004G034082P03LogH5_exact hBridge32
theorem q11EdgeS004G034082P03LogH3_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 3 3 = q11EdgeS004G034082P03LogH3 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH3 = N3.frac (192799444388432548624125668490169017156751805461055) (1344683807777358672593385399710449824801181764763173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P03LogH4 = N3.frac (15381389411354082318015092) (137904572062380725004692619) := rfl
  have hInt19 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137904572062380725004692619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192097686825336953227626485672921403543025966394739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517686911185380956089 : Int) * (15381389411354082318015092 : Int) * (192097686825336953227626485672921403543025966394739 : Int) = (100251080442227913785597545321087659103691295188 : Int) * 1392975475377583080855481 * 137904572062380725004692619 := rfl
  have hBridge23 : ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH4) = N3.frac (100251080442227913785597545321087659103691295188) (192097686825336953227626485672921403543025966394739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192097686825336953227626485672921403543025966394739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1344683807777358672593385399710449824801181764763173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192097686825336953227626485672921403543025966394739 + (100251080442227913785597545321087659103691295188 : Int) * 7) * (1344683807777358672593385399710449824801181764763173 : Int) = (192799444388432548624125668490169017156751805461055 : Int) * 7 * 192097686825336953227626485672921403543025966394739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH4)) = N3.frac (192799444388432548624125668490169017156751805461055) (1344683807777358672593385399710449824801181764763173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1344683807777358672593385399710449824801181764763173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1344683807777358672593385399710449824801181764763173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192799444388432548624125668490169017156751805461055 : Int) * 1344683807777358672593385399710449824801181764763173 = (192799444388432548624125668490169017156751805461055 : Int) * 1344683807777358672593385399710449824801181764763173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH4)) = q11EdgeS004G034082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 3 2 q11EdgeS004G034082P03LogH4 q11EdgeS004G034082P03LogH3 q11EdgeS004G034082P03LogH4_exact hBridge32
theorem q11EdgeS004G034082P03LogH2_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 2 4 = q11EdgeS004G034082P03LogH2 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH2 = N3.frac (1879394598447076248954734952143900964270741084852039400071174870750977070688) (9365557831856023730590974997217166643023288187479525485660145546071020006065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P03LogH3 = N3.frac (192799444388432548624125668490169017156751805461055) (1344683807777358672593385399710449824801181764763173) := rfl
  have hInt19 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1344683807777358672593385399710449824801181764763173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1873111566371204746118194999443433328604657637495905097132029109214204001213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517686911185380956089 : Int) * (192799444388432548624125668490169017156751805461055 : Int) * (1873111566371204746118194999443433328604657637495905097132029109214204001213 : Int) = (1256606415174300567307990540093527133216689471226860587829152307354613895 : Int) * 1392975475377583080855481 * 1344683807777358672593385399710449824801181764763173 := rfl
  have hBridge23 : ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH3) = N3.frac (1256606415174300567307990540093527133216689471226860587829152307354613895) (1873111566371204746118194999443433328604657637495905097132029109214204001213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1873111566371204746118194999443433328604657637495905097132029109214204001213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9365557831856023730590974997217166643023288187479525485660145546071020006065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1873111566371204746118194999443433328604657637495905097132029109214204001213 + (1256606415174300567307990540093527133216689471226860587829152307354613895 : Int) * 5) * (9365557831856023730590974997217166643023288187479525485660145546071020006065 : Int) = (1879394598447076248954734952143900964270741084852039400071174870750977070688 : Int) * 5 * 1873111566371204746118194999443433328604657637495905097132029109214204001213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH3)) = N3.frac (1879394598447076248954734952143900964270741084852039400071174870750977070688) (9365557831856023730590974997217166643023288187479525485660145546071020006065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9365557831856023730590974997217166643023288187479525485660145546071020006065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9365557831856023730590974997217166643023288187479525485660145546071020006065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1879394598447076248954734952143900964270741084852039400071174870750977070688 : Int) * 9365557831856023730590974997217166643023288187479525485660145546071020006065 = (1879394598447076248954734952143900964270741084852039400071174870750977070688 : Int) * 9365557831856023730590974997217166643023288187479525485660145546071020006065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH3)) = q11EdgeS004G034082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 2 3 q11EdgeS004G034082P03LogH3 q11EdgeS004G034082P03LogH2 q11EdgeS004G034082P03LogH3_exact hBridge32
theorem q11EdgeS004G034082P03LogH1_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 1 5 = q11EdgeS004G034082P03LogH1 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH1 = N3.frac (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987) (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P03LogH2 = N3.frac (1879394598447076248954734952143900964270741084852039400071174870750977070688) (9365557831856023730590974997217166643023288187479525485660145546071020006065) := rfl
  have hInt19 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9365557831856023730590974997217166643023288187479525485660145546071020006065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517686911185380956089 : Int) * (1879394598447076248954734952143900964270741084852039400071174870750977070688 : Int) * (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) = (12249305575251013761559874658760427255619709850076716580458633062572452366273626495563057977019232 : Int) * 1392975475377583080855481 * 9365557831856023730590974997217166643023288187479525485660145546071020006065 := rfl
  have hBridge23 : ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH2) = N3.frac (12249305575251013761559874658760427255619709850076716580458633062572452366273626495563057977019232) (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 + (12249305575251013761559874658760427255619709850076716580458633062572452366273626495563057977019232 : Int) * 3) * (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) = (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987 : Int) * 3 * 13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH2)) = N3.frac (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987) (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987 : Int) * 13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 = (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987 : Int) * 13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH2)) = q11EdgeS004G034082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 1 4 q11EdgeS004G034082P03LogH2 q11EdgeS004G034082P03LogH1 q11EdgeS004G034082P03LogH2_exact hBridge32
theorem q11EdgeS004G034082P03LogH0_exact : hsum (q11EdgeS004G034082P03LogY ^ 2) 0 6 = q11EdgeS004G034082P03LogH0 := by
  have hBridge1 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt2 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge6 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge8 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P03LogH0 = N3.frac (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308) (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P03LogH1 = N3.frac (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987) (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265) := rfl
  have hInt19 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6517686911185380956089 : Int) * (4360913429910548003032763795913880420402775506702247939466588367174118788104507246630570939979849987 : Int) * (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) = (28423068382940524921262010575330717123356967291944917955239797473019462431365672905543592621394239028642824181984854220843 : Int) * 1392975475377583080855481 * 13045992373005890967813611763765359979441467390556513668658389202334639007214700860405023646008492265 := rfl
  have hBridge23 : ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH1) = N3.frac (28423068382940524921262010575330717123356967291944917955239797473019462431365672905543592621394239028642824181984854220843) (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 + (28423068382940524921262010575330717123356967291944917955239797473019462431365672905543592621394239028642824181984854220843 : Int) * 1) * (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) = (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308 : Int) * 1 * 18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH1)) = N3.frac (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308) (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308 : Int) * 18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 = (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308 : Int) * 18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P03LogY ^ 2) * q11EdgeS004G034082P03LogH1)) = q11EdgeS004G034082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 0 5 q11EdgeS004G034082P03LogH1 q11EdgeS004G034082P03LogH0 q11EdgeS004G034082P03LogH1_exact hBridge32
theorem q11EdgeS004G034082P03LogP0_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P03LogP0 := by
  have hBridge1 : q11EdgeS004G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P03LogP1_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P03LogP1 := by
  have hBridge1 : q11EdgeS004G034082P03LogP1 = N3.frac (6517686911185380956089) (1392975475377583080855481) := rfl
  have hBridge2 : q11EdgeS004G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt4 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge8 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge10 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6517686911185380956089 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1 * 1392975475377583080855481 := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogP0 * (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6517686911185380956089 : Int) * 1392975475377583080855481 = (6517686911185380956089 : Int) * 1392975475377583080855481 := rfl
  have hBridge19 : (q11EdgeS004G034082P03LogP0 * (q11EdgeS004G034082P03LogY ^ 2)) = q11EdgeS004G034082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 0 q11EdgeS004G034082P03LogP0 q11EdgeS004G034082P03LogP1 q11EdgeS004G034082P03LogP0_exact hBridge19
theorem q11EdgeS004G034082P03LogP2_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P03LogP2 := by
  have hBridge1 : q11EdgeS004G034082P03LogP2 = N3.frac (42480242672237231983134248201038471746175921) (1940380675003403567955823087605266702454807741361) := rfl
  have hBridge2 : q11EdgeS004G034082P03LogP1 = N3.frac (6517686911185380956089) (1392975475377583080855481) := rfl
  have hBridge3 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt4 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge8 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge10 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge9.trans hBridge8
  have hInt11 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1940380675003403567955823087605266702454807741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6517686911185380956089 : Int) * (6517686911185380956089 : Int) * (1940380675003403567955823087605266702454807741361 : Int) = (42480242672237231983134248201038471746175921 : Int) * 1392975475377583080855481 * 1392975475377583080855481 := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogP1 * (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (42480242672237231983134248201038471746175921) (1940380675003403567955823087605266702454807741361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1940380675003403567955823087605266702454807741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940380675003403567955823087605266702454807741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42480242672237231983134248201038471746175921 : Int) * 1940380675003403567955823087605266702454807741361 = (42480242672237231983134248201038471746175921 : Int) * 1940380675003403567955823087605266702454807741361 := rfl
  have hBridge19 : (q11EdgeS004G034082P03LogP1 * (q11EdgeS004G034082P03LogY ^ 2)) = q11EdgeS004G034082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 1 q11EdgeS004G034082P03LogP1 q11EdgeS004G034082P03LogP2 q11EdgeS004G034082P03LogP1_exact hBridge19
theorem q11EdgeS004G034082P03LogP3_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P03LogP3 := by
  have hBridge1 : q11EdgeS004G034082P03LogP3 = N3.frac (276872921648819297984816736577390060361842854780047536564570132969) (2702902693176341624990180374377248670425191396097987153148671153267249641) := rfl
  have hBridge2 : q11EdgeS004G034082P03LogP2 = N3.frac (42480242672237231983134248201038471746175921) (1940380675003403567955823087605266702454807741361) := rfl
  have hBridge3 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt4 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge8 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge10 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge9.trans hBridge8
  have hInt11 : (1940380675003403567955823087605266702454807741361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2702902693176341624990180374377248670425191396097987153148671153267249641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42480242672237231983134248201038471746175921 : Int) * (6517686911185380956089 : Int) * (2702902693176341624990180374377248670425191396097987153148671153267249641 : Int) = (276872921648819297984816736577390060361842854780047536564570132969 : Int) * 1940380675003403567955823087605266702454807741361 * 1392975475377583080855481 := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogP2 * (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (276872921648819297984816736577390060361842854780047536564570132969) (2702902693176341624990180374377248670425191396097987153148671153267249641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2702902693176341624990180374377248670425191396097987153148671153267249641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2702902693176341624990180374377248670425191396097987153148671153267249641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276872921648819297984816736577390060361842854780047536564570132969 : Int) * 2702902693176341624990180374377248670425191396097987153148671153267249641 = (276872921648819297984816736577390060361842854780047536564570132969 : Int) * 2702902693176341624990180374377248670425191396097987153148671153267249641 := rfl
  have hBridge19 : (q11EdgeS004G034082P03LogP2 * (q11EdgeS004G034082P03LogY ^ 2)) = q11EdgeS004G034082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 2 q11EdgeS004G034082P03LogP2 q11EdgeS004G034082P03LogP3 q11EdgeS004G034082P03LogP2_exact hBridge19
theorem q11EdgeS004G034082P03LogP4_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P03LogP4 := by
  have hBridge1 : q11EdgeS004G034082P03LogP4 = N3.frac (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241) (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321) := rfl
  have hBridge2 : q11EdgeS004G034082P03LogP3 = N3.frac (276872921648819297984816736577390060361842854780047536564570132969) (2702902693176341624990180374377248670425191396097987153148671153267249641) := rfl
  have hBridge3 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt4 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge8 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge10 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge9.trans hBridge8
  have hInt11 : (2702902693176341624990180374377248670425191396097987153148671153267249641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276872921648819297984816736577390060361842854780047536564570132969 : Int) * (6517686911185380956089 : Int) * (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 : Int) = (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241 : Int) * 2702902693176341624990180374377248670425191396097987153148671153267249641 * 1392975475377583080855481 := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogP3 * (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241) (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241 : Int) * 3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 = (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241 : Int) * 3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 := rfl
  have hBridge19 : (q11EdgeS004G034082P03LogP3 * (q11EdgeS004G034082P03LogY ^ 2)) = q11EdgeS004G034082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 3 q11EdgeS004G034082P03LogP3 q11EdgeS004G034082P03LogP4 q11EdgeS004G034082P03LogP3_exact hBridge19
theorem q11EdgeS004G034082P03LogP5_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P03LogP5 := by
  have hBridge1 : q11EdgeS004G034082P03LogP5 = N3.frac (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449) (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401) := rfl
  have hBridge2 : q11EdgeS004G034082P03LogP4 = N3.frac (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241) (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321) := rfl
  have hBridge3 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt4 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge8 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge10 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge9.trans hBridge8
  have hInt11 : (3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1804571017492165044010261628482609252594048525368953462737791058122790066492087080198241 : Int) * (6517686911185380956089 : Int) * (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 : Int) = (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449 : Int) * 3765077163926664059975068330091012981079788568703178547953359077152853970336133004445894270132321 * 1392975475377583080855481 := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogP4 * (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449) (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449 : Int) * 5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 = (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449 : Int) * 5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 := rfl
  have hBridge19 : (q11EdgeS004G034082P03LogP4 * (q11EdgeS004G034082P03LogY ^ 2)) = q11EdgeS004G034082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 4 q11EdgeS004G034082P03LogP4 q11EdgeS004G034082P03LogP5 q11EdgeS004G034082P03LogP4_exact hBridge19
theorem q11EdgeS004G034082P03LogP6_exact : (q11EdgeS004G034082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P03LogP6 := by
  have hBridge1 : q11EdgeS004G034082P03LogP6 = N3.frac (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961) (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881) := rfl
  have hBridge2 : q11EdgeS004G034082P03LogP5 = N3.frac (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449) (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401) := rfl
  have hBridge3 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hInt4 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge8 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge10 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge9.trans hBridge8
  have hInt11 : (5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11761628901013169252950618264571854180174859087851361848878384168979427989043013439766817636203745336236039449 : Int) * (6517686911185380956089 : Int) * (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 : Int) = (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961 : Int) * 5244660152254027169323245982429823120528537286199558441431997004811479311013630591122743085242808008474766846835748101401 * 1392975475377583080855481 := rfl
  have hBridge15 : (q11EdgeS004G034082P03LogP5 * (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961) (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961 : Int) * 7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 = (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961 : Int) * 7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 := rfl
  have hBridge19 : (q11EdgeS004G034082P03LogP5 * (q11EdgeS004G034082P03LogY ^ 2)) = q11EdgeS004G034082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03LogY ^ 2) 5 q11EdgeS004G034082P03LogP5 q11EdgeS004G034082P03LogP6 q11EdgeS004G034082P03LogP5_exact hBridge19
def q11EdgeS004G034082P03LogPositive : QI := ⟨((912778388861 : Rat) / 1099511627776), ((912778388863 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P03LogPositive_exact : logPos q11EdgeS004G034082P03LogArgument q11EdgeS004G034082P03LogK = q11EdgeS004G034082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P03LogArgument q11EdgeS004G034082P03LogK q11EdgeS004G034082P03LogDown q11EdgeS004G034082P03LogUp q11EdgeS004G034082P03LogY q11EdgeS004G034082P03LogH0 q11EdgeS004G034082P03LogP6 q11EdgeS004G034082P03LogPositive
    q11EdgeS004G034082P03LogDown_exact q11EdgeS004G034082P03LogUp_exact q11EdgeS004G034082P03LogY_exact q11EdgeS004G034082P03LogH0_exact q11EdgeS004G034082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P03LogDown = N3.frac (630488006421) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082P03LogUp = N3.frac (1260976012843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P03LogY = N3.frac (80732192533) (1180243820309) := rfl
  have hBridge7 : q11EdgeS004G034082P03LogH0 = N3.frac (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308) (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465) := rfl
  have hBridge8 : q11EdgeS004G034082P03LogP6 = N3.frac (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961) (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (630488006421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630488006420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1180243820309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180243820308 rfl
  have hInt15 : (0 : Int) * 1180243820309 ≤ (80732192533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80732192533 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G034082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80732192533 : Int) * (18201170495943144666626309339694667829754738663973414917517109419144795275093595671145848382987723988393709948467852025575308 : Int) * (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) = (1469420400804441050647547305175446022665240827989000923914485591948025408353724865318201984378991654806463648965864138089699805546775164 : Int) * 1180243820309 * 18172747427560204141705047329119337112631381696681469999561869621671775812662229998240304790366329749365067124285867171354465 := rfl
  have hBridge21 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0) = N3.frac (1469420400804441050647547305175446022665240827989000923914485591948025408353724865318201984378991654806463648965864138089699805546775164) (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1469420400804441050647547305175446022665240827989000923914485591948025408353724865318201984378991654806463648965864138089699805546775164 : Int) * (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) = (2938840801608882101295094610350892045330481655978001847828971183896050816707449730636403968757983309612927297931728276179399611093550328 : Int) * 1 * 21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) = N3.frac (2938840801608882101295094610350892045330481655978001847828971183896050816707449730636403968757983309612927297931728276179399611093550328) (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8622487177039210448742749906180464500213208772586789963677055278138327232944878612390903327691544905250552855223150399444510304895611082798749724027685744229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80732192533 : Int) * (76658614742353229889417728449249472507316311052318526882866140433252603621983548208346394647218759973779285614061063808634340754961 : Int) * (8622487177039210448742749906180464500213208772586789963677055278138327232944878612390903327691544905250552855223150399444510304895611082798749724027685744229 : Int) = (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * 1180243820309 * 7305682968779920755179005633624204665967519771298464714134940085067025173374064211425667525512663679837899746980449664737538179604034516614628881 := rfl
  have hBridge31 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) = N3.frac (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213) (8622487177039210448742749906180464500213208772586789963677055278138327232944878612390903327691544905250552855223150399444510304895611082798749724027685744229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1180243820309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (80732192533 : Int) * (80732192533 : Int) * (1392975475377583080855481 : Int) = (6517686911185380956089 : Int) * 1180243820309 * 1180243820309 := rfl
  have hBridge36 : (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) = N3.frac (6517686911185380956089) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G034082P03LogY ^ 2) = (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogY) := pow_two q11EdgeS004G034082P03LogY
  have hBridge38 : (q11EdgeS004G034082P03LogY ^ 2) = N3.frac (6517686911185380956089) (1392975475377583080855481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1392975475377583080855481 - (6517686911185380956089 : Int) * 1) * (1392975475377583080855481 : Int) = (1386457788466397699899392 : Int) * 1 * 1392975475377583080855481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2)) = N3.frac (1386457788466397699899392) (1392975475377583080855481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8622487177039210448742749906180464500213208772586789963677055278138327232944878612390903327691544905250552855223150399444510304895611082798749724027685744229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1392975475377583080855481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8582142840179712683654093753153292768933593058855508799168038746404563413287678390946918256484961482757711611093456757867711518907494371119305004462876131328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1386457788466397699899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * 1392975475377583080855481 * (8582142840179712683654093753153292768933593058855508799168038746404563413287678390946918256484961482757711611093456757867711518907494371119305004462876131328 : Int) = (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * 8622487177039210448742749906180464500213208772586789963677055278138327232944878612390903327691544905250552855223150399444510304895611082798749724027685744229 * (1386457788466397699899392 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))) = N3.frac (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213) (8582142840179712683654093753153292768933593058855508799168038746404563413287678390946918256484961482757711611093456757867711518907494371119305004462876131328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8582142840179712683654093753153292768933593058855508799168038746404563413287678390946918256484961482757711611093456757867711518907494371119305004462876131328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * (4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 : Int) = (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * 1 * 8582142840179712683654093753153292768933593058855508799168038746404563413287678390946918256484961482757711611093456757867711518907494371119305004462876131328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2)))) = N3.frac (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213) (4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G034082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G034082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G034082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1260976012843 : Int) * 549755813888 - (630488006421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G034082P03LogUp - q11EdgeS004G034082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1260976012842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (630488006421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1260976012842 : Int) = (1 : Int) * 1099511627776 * (630488006421 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G034082P03LogUp - q11EdgeS004G034082P03LogDown) / q11EdgeS004G034082P03LogDown) = N3.frac (1) (1260976012842) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2938840801608882101295094610350892045330481655978001847828971183896050816707449730636403968757983309612927297931728276179399611093550328 : Int) * 4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 - (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * 21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685) * (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) = (97013779010795790977290645341049001971522580042784427551057438208319740762659407588246563410681434777568044402049542177642530221315310794575595338408553060583 : Int) * 21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 * 4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) = N3.frac (97013779010795790977290645341049001971522580042784427551057438208319740762659407588246563410681434777568044402049542177642530221315310794575595338408553060583) (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G034082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((97013779010795790977290645341049001971522580042784427551057438208319740762659407588246563410681434777568044402049542177642530221315310794575595338408553060583 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560) * (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 : Int) = (56055121261553015454911958752404636219454140231689856359695305748379604084214758750466186201599022311160555204310789988433451385217107069908166853685526533505263728486211127 : Int) * 708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogK : Rat) * L2.lo)) = N3.frac (56055121261553015454911958752404636219454140231689856359695305748379604084214758750466186201599022311160555204310789988433451385217107069908166853685526533505263728486211127) (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2938840801608882101295094610350892045330481655978001847828971183896050816707449730636403968757983309612927297931728276179399611093550328 : Int) * 4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 + (6188818044692733144926882352428319933809350675007095148350485588323965231033508965314708330215665543172663317841574935417465865625040026906213 : Int) * 21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685) * (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) = (97013779010797833287245393942986827842698881388362584636780190549718696422903554496772804468639988631317015571678789156537417941043998558311251601617432110873 : Int) * 21448272849414207571301889452787463294377707353372516419772873558488469184416653428954359673202510402993465289877372383736321301604829685 * 4291071420089856341827046876576646384466796529427754399584019373202281706643839195473459128242480741378855805546728378933855759453747185559652502231438065664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) = N3.frac (97013779010797833287245393942986827842698881388362584636780190549718696422903554496772804468639988631317015571678789156537417941043998558311251601617432110873) (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1260976012842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((97013779010797833287245393942986827842698881388362584636780190549718696422903554496772804468639988631317015571678789156537417941043998558311251601617432110873 : Int) * 1260976012842 + (1 : Int) * 708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560) * (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) = (97013779011359324368046422540481667939264089713776086648234323415718833563820285122846241843513132916409745657871287222346085212593323128385100871333089142553 : Int) * 708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 * 1260976012842 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogUp - q11EdgeS004G034082P03LogDown) / q11EdgeS004G034082P03LogDown)) = N3.frac (97013779011359324368046422540481667939264089713776086648234323415718833563820285122846241843513132916409745657871287222346085212593323128385100871333089142553) (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G034082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((97013779011359324368046422540481667939264089713776086648234323415718833563820285122846241843513132916409745657871287222346085212593323128385100871333089142553 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560) * (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 : Int) = (56055121261606758187099592646728699736466066158434966466222053130997046432417677826544415620775880412632916007150236472716046657204375757760415210813136202960538564346290633 : Int) * 708026784314826296401462734635146653437021427355579475931363196578376481596233467253120756160009322327511207915210182524086200309868285617342662868187280834560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogUp - q11EdgeS004G034082P03LogDown) / q11EdgeS004G034082P03LogDown)) + ((q11EdgeS004G034082P03LogK : Rat) * L2.hi)) = N3.frac (56055121261606758187099592646728699736466066158434966466222053130997046432417677826544415620775880412632916007150236472716046657204375757760415210813136202960538564346290633) (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (912778388861 : Int) * 67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 ≤ (56055121261553015454911958752404636219454140231689856359695305748379604084214758750466186201599022311160555204310789988433451385217107069908166853685526533505263728486211127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54141539057552784445637534112351392618709989622080791180603027578946857105708189754868182488884784733565466936291140646759156644580786111554437375134709172044896618573463552 rfl
  have hInt114 : (56055121261553015454911958752404636219454140231689856359695305748379604084214758750466186201599022311160555204310789988433451385217107069908166853685526533505263728486211127 : Int) * 1099511627776 < ((912778388861 : Int)+1) * 67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13381156895322953355100107664224330403466889054865798854965514575210445902965808815871635717903213687866189702351187856285563081015478309655151902913546827955103381426536447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogK : Rat) * L2.lo))) = N3.frac (912778388861) 1099511627776 := root129_rdn_cert (912778388861 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((912778388863 : Int)-1) * 67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 < (56055121261606758187099592646728699736466066158434966466222053130997046432417677826544415620775880412632916007150236472716046657204375757760415210813136202960538564346290633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45709602053432019251100937172373812916786457620706977489486009187216895790610202179246645461345194915711817014045539232237686247685750217144727511812995178012131237411422207 rfl
  have hInt118 : (56055121261606758187099592646728699736466066158434966466222053130997046432417677826544415620775880412632916007150236472716046657204375757760415210813136202960538564346290633 : Int) * 1099511627776 ≤ (912778388863 : Int) * 67522695952875737800737641776575723022176878676946590035568542154157303008673998570739818206787998421431656638642328503044719725596264421209589278048256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21813093899443718549636704604201910105390421056239612546082532966940407218063796391493172745442803505719839624596789270807033477910514204064861766235260821987868762588577792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogUp - q11EdgeS004G034082P03LogDown) / q11EdgeS004G034082P03LogDown)) + ((q11EdgeS004G034082P03LogK : Rat) * L2.hi))) = N3.frac (912778388863) 1099511627776 := root129_rup_cert (912778388863 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G034082P03LogPositive.lo = N3.frac (912778388861) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G034082P03LogPositive.hi = N3.frac (912778388863) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (912778388861 : Int) * 1099511627776 = (912778388861 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogK : Rat) * L2.lo))) = q11EdgeS004G034082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (912778388863 : Int) * 1099511627776 = (912778388863 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G034082P03LogY * q11EdgeS004G034082P03LogP6) / ((1 : Rat) - (q11EdgeS004G034082P03LogY ^ 2))))) + ((q11EdgeS004G034082P03LogUp - q11EdgeS004G034082P03LogDown) / q11EdgeS004G034082P03LogDown)) + ((q11EdgeS004G034082P03LogK : Rat) * L2.hi))) = q11EdgeS004G034082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G034082P03LogValue : QI := ⟨((912778388861 : Rat) / 1099511627776), ((912778388863 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P03LogValue_exact : logI q11EdgeS004G034082P03LogArgument = q11EdgeS004G034082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P03LogArgument q11EdgeS004G034082P03LogK q11EdgeS004G034082P03LogPositive q11EdgeS004G034082P03LogValue q11EdgeS004G034082P03LogK_exact q11EdgeS004G034082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P03LogArgument = N3.frac (10146305978768876954949593841639741177681) (4423550205955268288576222550843001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4423550205955268288576222550843001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4423550205955268288576222550843001562499 rfl
  have hInt7 : (0 : Int) * 4423550205955268288576222550843001562500 < (10146305978768876954949593841639741177681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10146305978768876954949593841639741177680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P03LogPositive.lo = N3.frac (912778388861) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082P03LogPositive.hi = N3.frac (912778388863) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G034082P03LogValue.lo = N3.frac (912778388861) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082P03LogValue.hi = N3.frac (912778388863) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (912778388861 : Int) * 1099511627776 = (912778388861 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082P03LogPositive.lo = q11EdgeS004G034082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (912778388863 : Int) * 1099511627776 = (912778388863 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G034082P03LogPositive.hi = q11EdgeS004G034082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P03AtanMagnitude : Rat := ((25423874071223945597 : Rat) / 21931574457500000000)
def q11EdgeS004G034082P03AtanReduced : Rat := ((21931574457500000000 : Rat) / 25423874071223945597)
def q11EdgeS004G034082P03AtanRatio : Rat := ((11454675616328163209 : Rat) / 167490219657395782388)
def q11EdgeS004G034082P03AtanDown : Rat := ((37597864097 : Rat) / 549755813888)
def q11EdgeS004G034082P03AtanUp : Rat := ((75195728195 : Rat) / 1099511627776)
def q11EdgeS004G034082P03AtanIndex : Nat := 3
theorem q11EdgeS004G034082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P03AtanArgument = q11EdgeS004G034082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P03AtanArgument = N3.frac (25423874071223945597) (21931574457500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21931574457500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21931574457499999999 rfl
  have hInt5 : (0 : Int) * 21931574457500000000 ≤ (25423874071223945597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25423874071223945597 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P03AtanMagnitude = N3.frac (25423874071223945597) (21931574457500000000) := rfl
  have hInt8 : (21931574457500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21931574457500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25423874071223945597 : Int) * 21931574457500000000 = (25423874071223945597 : Int) * 21931574457500000000 := rfl
  have hBridge11 : q11EdgeS004G034082P03AtanArgument = q11EdgeS004G034082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P03AtanMagnitude = q11EdgeS004G034082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P03AtanMagnitude = N3.frac (25423874071223945597) (21931574457500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21931574457500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21931574457499999999 rfl
  have hInt5 : (1 : Int) * 21931574457500000000 < (25423874071223945597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492299613723945596 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21931574457500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21931574457500000000 * (25423874071223945597 : Int) = (21931574457500000000 : Int) * 1 * (25423874071223945597 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082P03AtanMagnitude) = N3.frac (21931574457500000000) (25423874071223945597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082P03AtanReduced = N3.frac (21931574457500000000) (25423874071223945597) := rfl
  have hInt14 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21931574457500000000 : Int) * 25423874071223945597 = (21931574457500000000 : Int) * 25423874071223945597 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082P03AtanMagnitude) = q11EdgeS004G034082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082P03AtanIndex_exact : atIdx q11EdgeS004G034082P03AtanReduced = q11EdgeS004G034082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P03AtanReduced = N3.frac (21931574457500000000) (25423874071223945597) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (25423874071223945597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25423874071223945596 rfl
  have hInt12 : (1 : Int) * 25423874071223945597 ≤ (21931574457500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150028721588776054403 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (25423874071223945597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25423874071223945596 rfl
  have hInt24 : (3 : Int) * 25423874071223945597 ≤ (21931574457500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99180973446328163209 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (25423874071223945597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25423874071223945596 rfl
  have hInt36 : (5 : Int) * 25423874071223945597 ≤ (21931574457500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48333225303880272015 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P03AtanIndex]
theorem q11EdgeS004G034082P03AtanRatio_exact : (q11EdgeS004G034082P03AtanReduced - (q11EdgeS004G034082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P03AtanReduced * ((q11EdgeS004G034082P03AtanIndex : Rat) / 4)) = q11EdgeS004G034082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P03AtanReduced = N3.frac (21931574457500000000) (25423874071223945597) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101695496284895782388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21931574457500000000 : Int) * 4 - (3 : Int) * 25423874071223945597) * (101695496284895782388 : Int) = (11454675616328163209 : Int) * 25423874071223945597 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P03AtanReduced - ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (11454675616328163209) (101695496284895782388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21931574457500000000 : Int) * (3 : Int) * (25423874071223945597 : Int) = (16448680843125000000 : Int) * 25423874071223945597 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P03AtanReduced * ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (16448680843125000000) (25423874071223945597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 25423874071223945597 + (16448680843125000000 : Int) * 1) * (25423874071223945597 : Int) = (41872554914348945597 : Int) * 1 * 25423874071223945597 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P03AtanReduced * ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (41872554914348945597) (25423874071223945597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (101695496284895782388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25423874071223945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167490219657395782388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41872554914348945597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11454675616328163209 : Int) * 25423874071223945597 * (167490219657395782388 : Int) = (11454675616328163209 : Int) * 101695496284895782388 * (41872554914348945597 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P03AtanReduced - ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P03AtanReduced * ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11454675616328163209) (167490219657395782388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P03AtanRatio = N3.frac (11454675616328163209) (167490219657395782388) := rfl
  have hInt35 : (167490219657395782388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (167490219657395782388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11454675616328163209 : Int) * 167490219657395782388 = (11454675616328163209 : Int) * 167490219657395782388 := rfl
  have hBridge38 : ((q11EdgeS004G034082P03AtanReduced - ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P03AtanReduced * ((q11EdgeS004G034082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P03AtanDown_exact : rdn q11EdgeS004G034082P03AtanRatio = q11EdgeS004G034082P03AtanDown := by
  have hBridge1 : q11EdgeS004G034082P03AtanRatio = N3.frac (11454675616328163209) (167490219657395782388) := rfl
  have hInt2 : 0 < (167490219657395782388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75195728194 : Int) * 167490219657395782388 ≤ (11454675616328163209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44145719789765445912 rfl
  have hInt4 : (11454675616328163209 : Int) * 1099511627776 < ((75195728194 : Int)+1) * 167490219657395782388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123344499867630336475 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P03AtanRatio) = N3.frac (75195728194) 1099511627776 := root129_rdn_cert (75195728194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75195728194 : Int) * 549755813888 = (37597864097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P03AtanRatio) = q11EdgeS004G034082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P03AtanUp_exact : rup q11EdgeS004G034082P03AtanRatio = q11EdgeS004G034082P03AtanUp := by
  have hBridge1 : q11EdgeS004G034082P03AtanRatio = N3.frac (11454675616328163209) (167490219657395782388) := rfl
  have hInt2 : 0 < (167490219657395782388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75195728195 : Int)-1) * 167490219657395782388 < (11454675616328163209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44145719789765445911 rfl
  have hInt4 : (11454675616328163209 : Int) * 1099511627776 ≤ (75195728195 : Int) * 167490219657395782388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123344499867630336476 rfl
  have hBridge5 : (rup q11EdgeS004G034082P03AtanRatio) = N3.frac (75195728195) 1099511627776 := root129_rup_cert (75195728195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P03AtanUp = N3.frac (75195728195) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75195728195 : Int) * 1099511627776 = (75195728195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P03AtanRatio) = q11EdgeS004G034082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P03AtanH0 : Rat := ((8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G034082P03AtanH1 : Rat := ((9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G034082P03AtanH2 : Rat := ((19067956310981408707056052685197849938136439286139026729763249437166005637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G034082P03AtanH3 : Rat := ((9010270238269816260208844511216371099582967498175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G034082P03AtanH4 : Rat := ((3311823609478321895813303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G034082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P03AtanP1 : Rat := ((1413599384656481625409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G034082P03AtanP2 : Rat := ((1998263220301183499001930420611642594417281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G034082P03AtanP3 : Rat := ((2824743658599432375518437047338636086448284426887338380078292929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G034082P03AtanP4 : Rat := ((3993055897608456217143640037085796423087576109381446969860774678481542502707951432961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G034082P03AtanP5 : Rat := ((5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G034082P03AtanP6 : Rat := ((7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G034082P03AtanH6_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 6 0 = q11EdgeS004G034082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P03AtanH5_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 5 1 = q11EdgeS004G034082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1413599384656481625409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH6)) = q11EdgeS004G034082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P03AtanDown ^ 2) 5 0 q11EdgeS004G034082P03AtanH6 q11EdgeS004G034082P03AtanH5 q11EdgeS004G034082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f8d02fecc89be859 : q11EdgeS004G034082P03AtanH4 = N3.frac (3311823609478321895813303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanH4_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 4 2 = q11EdgeS004G034082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH4 = N3.frac (3311823609478321895813303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f8d02fecc89be859
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1413599384656481625409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1413599384656481625409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH5) = N3.frac (-1413599384656481625409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1413599384656481625409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311823609478321895813303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH5)) = N3.frac (3311823609478321895813303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311823609478321895813303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311823609478321895813303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH5)) = q11EdgeS004G034082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P03AtanDown ^ 2) 4 1 q11EdgeS004G034082P03AtanH5 q11EdgeS004G034082P03AtanH4 q11EdgeS004G034082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5bc6e17f29336512 : q11EdgeS004G034082P03AtanH3 = N3.frac (9010270238269816260208844511216371099582967498175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanH3_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 3 3 = q11EdgeS004G034082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH3 = N3.frac (9010270238269816260208844511216371099582967498175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5bc6e17f29336512
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P03AtanH4 = N3.frac (3311823609478321895813303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f8d02fecc89be859
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1413599384656481625409 : Int) * (3311823609478321895813303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4681591816449363739493627316518583505445015927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH4) = N3.frac (-4681591816449363739493627316518583505445015927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4681591816449363739493627316518583505445015927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9010270238269816260208844511216371099582967498175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH4)) = N3.frac (9010270238269816260208844511216371099582967498175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9010270238269816260208844511216371099582967498175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9010270238269816260208844511216371099582967498175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH4)) = q11EdgeS004G034082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P03AtanDown ^ 2) 3 2 q11EdgeS004G034082P03AtanH4 q11EdgeS004G034082P03AtanH3 q11EdgeS004G034082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02c1876ec6cc4f1d : q11EdgeS004G034082P03AtanH2 = N3.frac (19067956310981408707056052685197849938136439286139026729763249437166005637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanH2_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 2 4 = q11EdgeS004G034082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH2 = N3.frac (19067956310981408707056052685197849938136439286139026729763249437166005637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_02c1876ec6cc4f1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P03AtanH3 = N3.frac (9010270238269816260208844511216371099582967498175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5bc6e17f29336512
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1413599384656481625409 : Int) * (9010270238269816260208844511216371099582967498175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12736912464406822342618113006812923211606956943456960229453542241128575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH3) = N3.frac (-12736912464406822342618113006812923211606956943456960229453542241128575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12736912464406822342618113006812923211606956943456960229453542241128575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19067956310981408707056052685197849938136439286139026729763249437166005637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH3)) = N3.frac (19067956310981408707056052685197849938136439286139026729763249437166005637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19067956310981408707056052685197849938136439286139026729763249437166005637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19067956310981408707056052685197849938136439286139026729763249437166005637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH3)) = q11EdgeS004G034082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P03AtanDown ^ 2) 2 3 q11EdgeS004G034082P03AtanH3 q11EdgeS004G034082P03AtanH2 q11EdgeS004G034082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5f6bda9f9fc735d : q11EdgeS004G034082P03AtanH1 = N3.frac (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanH1_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 1 5 = q11EdgeS004G034082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH1 = N3.frac (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5f6bda9f9fc735d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P03AtanH2 = N3.frac (19067956310981408707056052685197849938136439286139026729763249437166005637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_02c1876ec6cc4f1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1413599384656481625409 : Int) * (19067956310981408707056052685197849938136439286139026729763249437166005637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-26954451307859994736007547193255929184724332204979407682529055781720488062467971403137816430533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH2) = N3.frac (-26954451307859994736007547193255929184724332204979407682529055781720488062467971403137816430533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-26954451307859994736007547193255929184724332204979407682529055781720488062467971403137816430533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH2)) = N3.frac (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH2)) = q11EdgeS004G034082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P03AtanDown ^ 2) 1 4 q11EdgeS004G034082P03AtanH2 q11EdgeS004G034082P03AtanH1 q11EdgeS004G034082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2edbec022b7fa1d : q11EdgeS004G034082P03AtanH0 = N3.frac (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanH0_exact : hsum (-q11EdgeS004G034082P03AtanDown ^ 2) 0 6 = q11EdgeS004G034082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge8 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (-1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P03AtanH0 = N3.frac (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2edbec022b7fa1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P03AtanH1 = N3.frac (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5f6bda9f9fc735d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1413599384656481625409 : Int) * (9610018308413433541069656791188903025370446462021325081726975073259934915361906385145773161740347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-13584715967310752110298505052128056791068865858177192788132774497015703229090191928702066838841279625771560049775676923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH1) = N3.frac (-13584715967310752110298505052128056791068865858177192788132774497015703229090191928702066838841279625771560049775676923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-13584715967310752110298505052128056791068865858177192788132774497015703229090191928702066838841279625771560049775676923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH1)) = N3.frac (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P03AtanDown ^ 2)) * q11EdgeS004G034082P03AtanH1)) = q11EdgeS004G034082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P03AtanDown ^ 2) 0 5 q11EdgeS004G034082P03AtanH1 q11EdgeS004G034082P03AtanH0 q11EdgeS004G034082P03AtanH1_exact hBridge33
theorem q11EdgeS004G034082P03AtanP0_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_86a25a2a2508bd20 : q11EdgeS004G034082P03AtanP1 = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanP1_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP1 = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86a25a2a2508bd20
  have hBridge2 : q11EdgeS004G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge10 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1413599384656481625409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03AtanP0 * (q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1413599384656481625409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1413599384656481625409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P03AtanP0 * (q11EdgeS004G034082P03AtanDown ^ 2)) = q11EdgeS004G034082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03AtanDown ^ 2) 0 q11EdgeS004G034082P03AtanP0 q11EdgeS004G034082P03AtanP1 q11EdgeS004G034082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_460c5cdd28808388 : q11EdgeS004G034082P03AtanP2 = N3.frac (1998263220301183499001930420611642594417281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanP2_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP2 = N3.frac (1998263220301183499001930420611642594417281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_460c5cdd28808388
  have hBridge2 : q11EdgeS004G034082P03AtanP1 = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86a25a2a2508bd20
  have hBridge3 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge10 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1413599384656481625409 : Int) * (1413599384656481625409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1998263220301183499001930420611642594417281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03AtanP1 * (q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (1998263220301183499001930420611642594417281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1998263220301183499001930420611642594417281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1998263220301183499001930420611642594417281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P03AtanP1 * (q11EdgeS004G034082P03AtanDown ^ 2)) = q11EdgeS004G034082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03AtanDown ^ 2) 1 q11EdgeS004G034082P03AtanP1 q11EdgeS004G034082P03AtanP2 q11EdgeS004G034082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bbf127936c6125cf : q11EdgeS004G034082P03AtanP3 = N3.frac (2824743658599432375518437047338636086448284426887338380078292929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanP3_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP3 = N3.frac (2824743658599432375518437047338636086448284426887338380078292929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbf127936c6125cf
  have hBridge2 : q11EdgeS004G034082P03AtanP2 = N3.frac (1998263220301183499001930420611642594417281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_460c5cdd28808388
  have hBridge3 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge10 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1998263220301183499001930420611642594417281 : Int) * (1413599384656481625409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2824743658599432375518437047338636086448284426887338380078292929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03AtanP2 * (q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (2824743658599432375518437047338636086448284426887338380078292929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2824743658599432375518437047338636086448284426887338380078292929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2824743658599432375518437047338636086448284426887338380078292929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P03AtanP2 * (q11EdgeS004G034082P03AtanDown ^ 2)) = q11EdgeS004G034082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03AtanDown ^ 2) 2 q11EdgeS004G034082P03AtanP2 q11EdgeS004G034082P03AtanP3 q11EdgeS004G034082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd24fcec619434a8 : q11EdgeS004G034082P03AtanP4 = N3.frac (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanP4_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP4 = N3.frac (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd24fcec619434a8
  have hBridge2 : q11EdgeS004G034082P03AtanP3 = N3.frac (2824743658599432375518437047338636086448284426887338380078292929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbf127936c6125cf
  have hBridge3 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge10 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2824743658599432375518437047338636086448284426887338380078292929 : Int) * (1413599384656481625409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03AtanP3 * (q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P03AtanP3 * (q11EdgeS004G034082P03AtanDown ^ 2)) = q11EdgeS004G034082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03AtanDown ^ 2) 3 q11EdgeS004G034082P03AtanP3 q11EdgeS004G034082P03AtanP4 q11EdgeS004G034082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d3e9311c3d911b5 : q11EdgeS004G034082P03AtanP5 = N3.frac (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanP5_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP5 = N3.frac (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d3e9311c3d911b5
  have hBridge2 : q11EdgeS004G034082P03AtanP4 = N3.frac (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd24fcec619434a8
  have hBridge3 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge10 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3993055897608456217143640037085796423087576109381446969860774678481542502707951432961 : Int) * (1413599384656481625409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03AtanP4 * (q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P03AtanP4 * (q11EdgeS004G034082P03AtanDown ^ 2)) = q11EdgeS004G034082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03AtanDown ^ 2) 4 q11EdgeS004G034082P03AtanP4 q11EdgeS004G034082P03AtanP5 q11EdgeS004G034082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d57fa43ce332528 : q11EdgeS004G034082P03AtanP6 = N3.frac (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanP6_exact : (q11EdgeS004G034082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P03AtanP6 = N3.frac (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d57fa43ce332528
  have hBridge2 : q11EdgeS004G034082P03AtanP5 = N3.frac (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d3e9311c3d911b5
  have hBridge3 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37597864097 : Int) * (37597864097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413599384656481625409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P03AtanDown ^ 2) = (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanDown) := pow_two q11EdgeS004G034082P03AtanDown
  have hBridge10 : (q11EdgeS004G034082P03AtanDown ^ 2) = N3.frac (1413599384656481625409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5644581359758248607756212609235887241598893641690540276264586331626845732559250875718820636762867977706049 : Int) * (1413599384656481625409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P03AtanP5 * (q11EdgeS004G034082P03AtanDown ^ 2)) = N3.frac (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P03AtanP5 * (q11EdgeS004G034082P03AtanDown ^ 2)) = q11EdgeS004G034082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P03AtanDown ^ 2) 5 q11EdgeS004G034082P03AtanP5 q11EdgeS004G034082P03AtanP6 q11EdgeS004G034082P03AtanP5_exact hBridge19
def q11EdgeS004G034082P03AtanSeries : QI := ⟨((1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903 : Rat) / (45045 * 2 ^ 507)), ((1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G034082P03AtanShifted : QI := ⟨((1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G034082P03AtanPositive : QI := ⟨((1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G034082P03AtanValue : QI := ⟨((944493053827 : Rat) / 1099511627776), ((944493053829 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fa9559300a013747 : q11EdgeS004G034082P03AtanSeries.lo = N3.frac (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c5b42d49e142970 : q11EdgeS004G034082P03AtanSeries.hi = N3.frac (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanSeries_exact : atser q11EdgeS004G034082P03AtanRatio = q11EdgeS004G034082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P03AtanRatio q11EdgeS004G034082P03AtanDown q11EdgeS004G034082P03AtanUp q11EdgeS004G034082P03AtanH0 q11EdgeS004G034082P03AtanP6 q11EdgeS004G034082P03AtanSeries
    q11EdgeS004G034082P03AtanDown_exact q11EdgeS004G034082P03AtanUp_exact q11EdgeS004G034082P03AtanH0_exact q11EdgeS004G034082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P03AtanDown = N3.frac (37597864097) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082P03AtanUp = N3.frac (75195728195) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P03AtanH0 = N3.frac (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2edbec022b7fa1d
  have hBridge7 : q11EdgeS004G034082P03AtanP6 = N3.frac (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d57fa43ce332528
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37597864097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37597864097 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (37597864097 : Int) * (8724204178145128958004701427555719740623414114760240260296080770828515556818131233258525617844437612879506263080663839237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (328011443044380136105599984560301841702979213942907075045679949803345529997498379853565052646308123456438773315767127576174982173989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanH0) = N3.frac (328011443044380136105599984560301841702979213942907075045679949803345529997498379853565052646308123456438773315767127576174982173989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37597864097 : Int) * (7979176736797706566650478195903792653546611448834351631067930186544084383340182171187777737625775950233216549574759822731399041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) = N3.frac (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) / (13 : Rat)) = N3.frac (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((328011443044380136105599984560301841702979213942907075045679949803345529997498379853565052646308123456438773315767127576174982173989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanH0) - ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) / (13 : Rat))) = N3.frac (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((328011443044380136105599984560301841702979213942907075045679949803345529997498379853565052646308123456438773315767127576174982173989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (300000002556064110474209151709652538274912502308138221690002322128768342744124220191540456446696047621039511286083082956470952478194130977 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1288759883532565703244374091079908351863116360826405764285282310072718439123956147589817809114682623237347340810703037183903506663362324201284801534714617513 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanH0) + ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) / (13 : Rat))) = N3.frac (1288759883532565703244374091079908351863116360826405764285282310072718439123956147589817809114682623237347340810703037183903506663362324201284801534714617513) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75195728195 : Int) * 549755813888 - (37597864097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G034082P03AtanUp - q11EdgeS004G034082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1288759883532565703244374091079908351863116360826405764285282310072718439123956147589817809114682623237347340810703037183903506663362324201284801534714617513 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanH0) + ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P03AtanUp - q11EdgeS004G034082P03AtanDown)) = N3.frac (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082P03AtanSeries.lo = N3.frac (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa9559300a013747
  have hBridge52 : q11EdgeS004G034082P03AtanSeries.hi = N3.frac (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c5b42d49e142970
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanH0) - ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) / (13 : Rat))) = q11EdgeS004G034082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanH0) + ((q11EdgeS004G034082P03AtanDown * q11EdgeS004G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P03AtanUp - q11EdgeS004G034082P03AtanDown)) = q11EdgeS004G034082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51bdcf6becb922e9 : q11EdgeS004G034082P03AtanShifted.lo = N3.frac (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f1fbcfbf590df50 : q11EdgeS004G034082P03AtanShifted.hi = N3.frac (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanShifted_exact : atanS q11EdgeS004G034082P03AtanReduced = q11EdgeS004G034082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P03AtanReduced q11EdgeS004G034082P03AtanRatio q11EdgeS004G034082P03AtanIndex q11EdgeS004G034082P03AtanSeries q11EdgeS004G034082P03AtanShifted
    q11EdgeS004G034082P03AtanIndex_exact q11EdgeS004G034082P03AtanRatio_exact q11EdgeS004G034082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P03AtanSeries.lo = N3.frac (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa9559300a013747
  have hBridge9 : q11EdgeS004G034082P03AtanSeries.hi = N3.frac (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c5b42d49e142970
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1288759883532563624244356377555622765593695012934315519141641314674842127407863795225202592333836695861984165207093023380090294107597435857584127649386946903 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P03AtanSeries.lo) = N3.frac (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1288759883549731128470080129905907381064292285660688674848800819043720724920626663944204569656469633541606983857687217373401036122386427480639481809570799273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P03AtanSeries.hi) = N3.frac (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P03AtanShifted.lo = N3.frac (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51bdcf6becb922e9
  have hBridge21 : q11EdgeS004G034082P03AtanShifted.hi = N3.frac (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f1fbcfbf590df50
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P03AtanSeries.lo) = q11EdgeS004G034082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P03AtanSeries.hi) = q11EdgeS004G034082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9232d56b8a91ad81 : q11EdgeS004G034082P03AtanPositive.lo = N3.frac (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6acc0b8d98628a57 : q11EdgeS004G034082P03AtanPositive.hi = N3.frac (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P03AtanPositive_exact : atanP q11EdgeS004G034082P03AtanMagnitude = q11EdgeS004G034082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P03AtanMagnitude q11EdgeS004G034082P03AtanReduced q11EdgeS004G034082P03AtanShifted q11EdgeS004G034082P03AtanPositive
    q11EdgeS004G034082P03AtanReduced_exact q11EdgeS004G034082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P03AtanMagnitude = N3.frac (25423874071223945597) (21931574457500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21931574457500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21931574457499999999 rfl
  have hInt7 : (1 : Int) * 21931574457500000000 < (25423874071223945597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492299613723945596 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082P03AtanShifted.lo = N3.frac (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51bdcf6becb922e9
  have hBridge24 : q11EdgeS004G034082P03AtanShifted.hi = N3.frac (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f1fbcfbf590df50
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1281159641337275490334338461411676678276293435347799161640142285409716040882763825140101589289656394282958752569832180835317730386347691944823372911663633944114907745854553 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P03AtanShifted.hi) = N3.frac (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1281159641335638269546851685347598549993837559822061985336751388573218556794498019823413438719684245955971811993457821785859699836090551558425299844066639874648206286805927 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P03AtanShifted.lo) = N3.frac (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082P03AtanPositive.lo = N3.frac (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9232d56b8a91ad81
  have hBridge46 : q11EdgeS004G034082P03AtanPositive.hi = N3.frac (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6acc0b8d98628a57
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082P03AtanShifted.hi) = q11EdgeS004G034082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082P03AtanShifted.lo) = q11EdgeS004G034082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082P03AtanValue_exact : atanI q11EdgeS004G034082P03AtanArgument = q11EdgeS004G034082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P03AtanArgument q11EdgeS004G034082P03AtanMagnitude q11EdgeS004G034082P03AtanPositive q11EdgeS004G034082P03AtanValue
    q11EdgeS004G034082P03AtanMagnitude_exact q11EdgeS004G034082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P03AtanArgument = N3.frac (25423874071223945597) (21931574457500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21931574457500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21931574457499999999 rfl
  have hInt7 : (0 : Int) * 21931574457500000000 ≤ (25423874071223945597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25423874071223945597 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P03AtanPositive.lo = N3.frac (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9232d56b8a91ad81
  have hBridge10 : q11EdgeS004G034082P03AtanPositive.hi = N3.frac (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6acc0b8d98628a57
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (944493053827 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1527656939410319388663830823763679367377815955253882402992533434203643709252757469312234472334497225800555786800367580695563145799465818814725930910310697478395831204708352 rfl
  have hInt13 : (1546156396072453138812752435544548719298100218696625467008268643139187420321423388313097378935427510927817227166233870728430953141451636107801599253694635604650341244885927 : Int) * 1099511627776 < ((944493053827 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 272268352736674148137244980601545288525487767451316003285235848949314626428987712874251139345438720962892585837888564307002666225795503574033633607065302521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P03AtanPositive.lo) = N3.frac (944493053827) 1099511627776 := root129_rdn_cert (944493053827 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((944493053829 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1527874950236809513370358395644368601500918171348758224871167956786035646890725263963525194415229790095709634706860691693498903398728542871634555534082746286329696782123007 rfl
  have hInt17 : (1546156396074090359609238838069361815264561473244188766591176058589210896441078040045550321183808385165736595801007909511706225554900057219212501381417936286060840526521433 : Int) * 1099511627776 ≤ (944493053829 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272050341910184023430717408720856054402385551356440181406601326366922688791019918222960417264706156667738737931395453309066908626532779517125008983293253713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G034082P03AtanPositive.hi) = N3.frac (944493053829) 1099511627776 := root129_rup_cert (944493053829 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P03AtanValue.lo = N3.frac (944493053827) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P03AtanValue.hi = N3.frac (944493053829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (944493053827 : Int) * 1099511627776 = (944493053827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P03AtanPositive.lo) = q11EdgeS004G034082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (944493053829 : Int) * 1099511627776 = (944493053829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P03AtanPositive.hi) = q11EdgeS004G034082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P03 : EV := ⟨⟨((98411608505 : Rat) / 549755813888), ((98411608507 : Rat) / 549755813888)⟩, ⟨((912778388861 : Rat) / 2199023255552), ((912778388863 : Rat) / 2199023255552)⟩, ⟨((944493053827 : Rat) / 1099511627776), ((944493053829 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082P03AtU_exact : edge q11EdgeS004G034082P03U q11EdgeS004G034082Y = q11EdgeS004G034082P03 := by
  refine q11Edge082_exact q11EdgeS004G034082P03U q11EdgeS004G034082Y q11EdgeS004G034082P03LogArgument q11EdgeS004G034082P03AtanArgument q11EdgeS004G034082P03LogValue q11EdgeS004G034082P03AtanValue q11EdgeS004G034082P03
    q11EdgeS004G034082P03LogArgument_exact q11EdgeS004G034082P03AtanArgument_exact q11EdgeS004G034082P03LogValue_exact q11EdgeS004G034082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P03U = N3.frac (76271622213671836791) (66509775266161201250) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (66509775266161201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66509775266161201249 rfl
  have hInt18 : (0 : Int) * 66509775266161201250 ≤ (76271622213671836791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76271622213671836791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P03LogValue.lo = N3.frac (912778388861) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082P03LogValue.hi = N3.frac (912778388863) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (912778388861 : Int) * (2199023255552 : Int) = (912778388861 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) = N3.frac (912778388861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (912778388863 : Int) * (2199023255552 : Int) = (912778388863 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) = N3.frac (912778388863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P03AtanValue.lo = N3.frac (944493053827) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P03AtanValue.hi = N3.frac (944493053829) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((912778388861 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1286244866691 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1286244866691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76271622213671836791 : Int) * (-1286244866691 : Int) * (146256542531825692074406051840000 : Int) = (-98103982546530646030860904228581 : Int) * 66509775266161201250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) - (1 : Rat))) = N3.frac (-98103982546530646030860904228581) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (944493053827 : Int) * (457051695411955287732518912 : Int) = (388391620023720109197234375 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.lo) = N3.frac (388391620023720109197234375) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-98103982546530646030860904228581 : Int) * 457051695411955287732518912 + (388391620023720109197234375 : Int) * 146256542531825692074406051840000) * (146256542531825692074406051840000 : Int) = (26181335861059788912254095771419 : Int) * 146256542531825692074406051840000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.lo)) = N3.frac (26181335861059788912254095771419) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((912778388863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1286244866689 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1286244866689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (66509775266161201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (76271622213671836791 : Int) * (-1286244866689 : Int) * (146256542531825692074406051840000 : Int) = (-98103982546378102786433560554999 : Int) * 66509775266161201250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) - (1 : Rat))) = N3.frac (-98103982546378102786433560554999) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (944493053829 : Int) * (457051695411955287732518912 : Int) = (388391620024542543239390625 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.hi) = N3.frac (388391620024542543239390625) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-98103982546378102786433560554999 : Int) * 457051695411955287732518912 + (388391620024542543239390625 : Int) * 146256542531825692074406051840000) * (146256542531825692074406051840000 : Int) = (26181335861475511050171439445001 : Int) * 146256542531825692074406051840000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.hi)) = N3.frac (26181335861475511050171439445001) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (146256542531825692074406051840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (196823217010 : Int) * 146256542531825692074406051840000 ≤ (26181335861059788912254095771419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70188056717197866794273308934144 rfl
  have hInt80 : (26181335861059788912254095771419 : Int) * 1099511627776 < ((196823217010 : Int)+1) * 146256542531825692074406051840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76068485814627825280132742905855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.lo))) = N3.frac (196823217010) 1099511627776 := root129_rdn_cert (196823217010 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (146256542531825692074406051840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((196823217014 : Int)-1) * 146256542531825692074406051840000 < (26181335861475511050171439445001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88509753685738103653215582027775 rfl
  have hInt84 : (26181335861475511050171439445001 : Int) * 1099511627776 ≤ (196823217014 : Int) * 146256542531825692074406051840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57746788846087588421190469812224 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.hi))) = N3.frac (196823217014) 1099511627776 := root129_rup_cert (196823217014 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P03.g.lo = N3.frac (98411608505) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (196823217010 : Int) * 549755813888 = (98411608505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.lo))) = q11EdgeS004G034082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P03.g.hi = N3.frac (98411608507) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (196823217014 : Int) * 549755813888 = (98411608507 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P03AtanValue.hi))) = q11EdgeS004G034082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P03.l.lo = N3.frac (912778388861) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (912778388861 : Int) * 2199023255552 = (912778388861 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.lo) = q11EdgeS004G034082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P03.l.hi = N3.frac (912778388863) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (912778388863 : Int) * 2199023255552 = (912778388863 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P03LogValue.hi) = q11EdgeS004G034082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P03.a.lo = N3.frac (944493053827) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (944493053827 : Int) * 1099511627776 = (944493053827 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P03AtanValue.lo = q11EdgeS004G034082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P03.a.hi = N3.frac (944493053829) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (944493053829 : Int) * 1099511627776 = (944493053829 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082P03AtanValue.hi = q11EdgeS004G034082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P03_exact : edge (q11EdgeS004G034082X - pinnedEdge 3) q11EdgeS004G034082Y = q11EdgeS004G034082P03 := by
  rw [q11EdgeS004G034082P03U_exact]
  exact q11EdgeS004G034082P03AtU_exact

end Li2Lean.P0.Q11Data
end
