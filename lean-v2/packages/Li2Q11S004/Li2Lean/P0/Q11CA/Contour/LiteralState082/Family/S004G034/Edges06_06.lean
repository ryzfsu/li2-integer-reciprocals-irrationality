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
def q11EdgeS004G034082P06U : Rat := ((205321825955445545289 : Rat) / 266039101064644805000)
def q11EdgeS004G034082P06LogArgument : Rat := ((111420182192299036386691454862594550093521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082P06AtanArgument : Rat := ((68440608651815181763 : Rat) / 87726297830000000000)
theorem q11EdgeS004G034082P06U_exact : q11EdgeS004G034082X - pinnedEdge 6 = q11EdgeS004G034082P06U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (32 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (205321825955445545289 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 6) = N3.frac (205321825955445545289) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P06U = N3.frac (205321825955445545289) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (205321825955445545289 : Int) * 266039101064644805000 = (205321825955445545289 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 6) = q11EdgeS004G034082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P06LogArgument_exact : q11EdgeS004G034082P06U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P06LogArgument := by
  have hBridge1 : q11EdgeS004G034082P06U = N3.frac (205321825955445545289) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (205321825955445545289 : Int) * (205321825955445545289 : Int) * (70776803295284292617219560813488025000000 : Int) = (42157052213678272006591454862594550093521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082P06U * q11EdgeS004G034082P06U) = N3.frac (42157052213678272006591454862594550093521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06U ^ 2) = (q11EdgeS004G034082P06U * q11EdgeS004G034082P06U) := pow_two q11EdgeS004G034082P06U
  have hBridge8 : (q11EdgeS004G034082P06U ^ 2) = N3.frac (42157052213678272006591454862594550093521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((42157052213678272006591454862594550093521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (111420182192299036386691454862594550093521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P06U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (111420182192299036386691454862594550093521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P06LogArgument = N3.frac (111420182192299036386691454862594550093521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111420182192299036386691454862594550093521 : Int) * 70776803295284292617219560813488025000000 = (111420182192299036386691454862594550093521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P06U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P06AtanArgument_exact : q11EdgeS004G034082P06U / q11EdgeS004G034082Y = q11EdgeS004G034082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P06U = N3.frac (205321825955445545289) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (205321825955445545289 : Int) * 53207820212928961 * (87726297830000000000 : Int) = (68440608651815181763 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P06U / q11EdgeS004G034082Y) = N3.frac (68440608651815181763) (87726297830000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P06AtanArgument = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hInt10 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68440608651815181763 : Int) * 87726297830000000000 = (68440608651815181763 : Int) * 87726297830000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P06U / q11EdgeS004G034082Y) = q11EdgeS004G034082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P06LogK : Int := 1
def q11EdgeS004G034082P06LogDown : Rat := ((865451533451 : Rat) / 1099511627776)
def q11EdgeS004G034082P06LogUp : Rat := ((216362883363 : Rat) / 274877906944)
def q11EdgeS004G034082P06LogY : Rat := ((-234060094325 : Rat) / 1964963161227)
theorem q11EdgeS004G034082P06LogK_exact : logRed q11EdgeS004G034082P06LogArgument = q11EdgeS004G034082P06LogK := by
  have hBridge1 : q11EdgeS004G034082P06LogArgument = N3.frac (111420182192299036386691454862594550093521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-32655001721180067687564059703187053351119 : Int) * 111420182192299036386691454862594550093521 + (51407044001182550408188328462069490630796 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P06LogArgument.num = (111420182192299036386691454862594550093521 : Int) ∧ q11EdgeS004G034082P06LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-32655001721180067687564059703187053351119) (51407044001182550408188328462069490630796) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 111420182192299036386691454862594550093521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (111420182192299036386691454862594550093521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 111420182192299036386691454862594550093521 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111420182192299036386691454862594550093521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (111420182192299036386691454862594550093521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P06LogArgument / pow2z (1 : Int)) = N3.frac (111420182192299036386691454862594550093521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (141553606590568585234439121626976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141553606590568585234439121626976049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (111420182192299036386691454862594550093521 : Int) * 3 ≤ (4 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231953879785377231777682121920120549719437 rfl
  have hBridge42 : (q11EdgeS004G034082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (141553606590568585234439121626976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141553606590568585234439121626976049999999 rfl
  have hInt45 : (2 : Int) * 141553606590568585234439121626976050000000 ≤ (111420182192299036386691454862594550093521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51153333395759938691196121333831550280563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 111420182192299036386691454862594550093521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G034082P06LogDown_exact : rdn (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK) = q11EdgeS004G034082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogArgument = N3.frac (111420182192299036386691454862594550093521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111420182192299036386691454862594550093521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (111420182192299036386691454862594550093521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK) = N3.frac (111420182192299036386691454862594550093521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141553606590568585234439121626976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865451533451 : Int) * 141553606590568585234439121626976050000000 ≤ (111420182192299036386691454862594550093521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26039744154440771069043707482799191239296 rfl
  have hInt18 : (111420182192299036386691454862594550093521 : Int) * 1099511627776 < ((865451533451 : Int)+1) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115513862436127814165395414144176858760703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK)) = N3.frac (865451533451) 1099511627776 := root129_rdn_cert (865451533451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P06LogDown = N3.frac (865451533451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865451533451 : Int) * 1099511627776 = (865451533451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK)) = q11EdgeS004G034082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P06LogUp_exact : rup (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK) = q11EdgeS004G034082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogArgument = N3.frac (111420182192299036386691454862594550093521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141553606590568585234439121626976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111420182192299036386691454862594550093521 : Int) * 1 * (141553606590568585234439121626976050000000 : Int) = (111420182192299036386691454862594550093521 : Int) * 70776803295284292617219560813488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK) = N3.frac (111420182192299036386691454862594550093521) (141553606590568585234439121626976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141553606590568585234439121626976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865451533452 : Int)-1) * 141553606590568585234439121626976050000000 < (111420182192299036386691454862594550093521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26039744154440771069043707482799191239295 rfl
  have hInt18 : (111420182192299036386691454862594550093521 : Int) * 1099511627776 ≤ (865451533452 : Int) * 141553606590568585234439121626976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115513862436127814165395414144176858760704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK)) = N3.frac (865451533452) 1099511627776 := root129_rup_cert (865451533452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P06LogUp = N3.frac (216362883363) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865451533452 : Int) * 274877906944 = (216362883363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P06LogArgument / pow2z q11EdgeS004G034082P06LogK)) = q11EdgeS004G034082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P06LogY_exact : logCoordinate q11EdgeS004G034082P06LogDown = q11EdgeS004G034082P06LogY := by
  have hBridge1 : q11EdgeS004G034082P06LogDown = N3.frac (865451533451) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((865451533451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-234060094325 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P06LogDown - (1 : Rat)) = N3.frac (-234060094325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((865451533451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1964963161227 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P06LogDown + (1 : Rat)) = N3.frac (1964963161227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-234060094325 : Int) * 1099511627776 * (1964963161227 : Int) = (-234060094325 : Int) * 1099511627776 * (1964963161227 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P06LogDown - (1 : Rat)) / (q11EdgeS004G034082P06LogDown + (1 : Rat))) = N3.frac (-234060094325) (1964963161227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P06LogDown = ((q11EdgeS004G034082P06LogDown - (1 : Rat)) / (q11EdgeS004G034082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P06LogDown = N3.frac (-234060094325) (1964963161227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt23 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-234060094325 : Int) * 1964963161227 = (-234060094325 : Int) * 1964963161227 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P06LogDown = q11EdgeS004G034082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P06LogH0 : Rat := ((22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116 : Rat) / 22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991)
def q11EdgeS004G034082P06LogH1 : Rat := ((1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293 : Rat) / 5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879)
def q11EdgeS004G034082P06LogH2 : Rat := ((1492533024165859734149326389181863831915162328746372275913357512211564351776 : Rat) / 7386963465176287636949959183306227063378533104698713171410823662566273430755)
def q11EdgeS004G034082P06LogH3 : Rat := ((55272692113281421383912775740866214158507918351917 : Rat) / 382637139595620391869821508741215161996936031705919)
def q11EdgeS004G034082P06LogH4 : Rat := ((1591294060169263267868572 : Rat) / 14157294158257085719200273)
def q11EdgeS004G034082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P06LogP1 : Rat := ((54784127755427897205625 : Rat) / 3861080224979205196145529)
def q11EdgeS004G034082P06LogP2 : Rat := ((3001300653923045290383118105262331683531640625 : Rat) / 14907940503725469813109928911995395921958546689841)
def q11EdgeS004G034082P06LogP3 : Rat := ((164423638456969403290053971447490369662697725919703137729709228515625 : Rat) / 57560754274100942625584097532256314779572985231418544192811612955061870889)
def q11EdgeS004G034082P06LogP4 : Rat := ((9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625 : Rat) / 222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281)
def q11EdgeS004G034082P06LogP5 : Rat := ((493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625 : Rat) / 858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649)
def q11EdgeS004G034082P06LogP6 : Rat := ((27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625 : Rat) / 3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321)
theorem q11EdgeS004G034082P06LogH6_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 6 0 = q11EdgeS004G034082P06LogH6 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P06LogH5_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 5 1 = q11EdgeS004G034082P06LogH5 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54784127755427897205625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3861080224979205196145529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH6)) = q11EdgeS004G034082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 5 0 q11EdgeS004G034082P06LogH6 q11EdgeS004G034082P06LogH5 q11EdgeS004G034082P06LogH6_exact hBridge32
theorem q11EdgeS004G034082P06LogH4_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 4 2 = q11EdgeS004G034082P06LogH4 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH4 = N3.frac (1591294060169263267868572) (14157294158257085719200273) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42471882474771257157600819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54784127755427897205625 : Int) * (1 : Int) * (42471882474771257157600819 : Int) = (54784127755427897205625 : Int) * 3861080224979205196145529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH5) = N3.frac (54784127755427897205625) (42471882474771257157600819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42471882474771257157600819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14157294158257085719200273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42471882474771257157600819 + (54784127755427897205625 : Int) * 9) * (14157294158257085719200273 : Int) = (1591294060169263267868572 : Int) * 9 * 42471882474771257157600819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH5)) = N3.frac (1591294060169263267868572) (14157294158257085719200273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14157294158257085719200273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14157294158257085719200273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1591294060169263267868572 : Int) * 14157294158257085719200273 = (1591294060169263267868572 : Int) * 14157294158257085719200273 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH5)) = q11EdgeS004G034082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 4 1 q11EdgeS004G034082P06LogH5 q11EdgeS004G034082P06LogH4 q11EdgeS004G034082P06LogH5_exact hBridge32
theorem q11EdgeS004G034082P06LogH3_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 3 3 = q11EdgeS004G034082P06LogH3 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH3 = N3.frac (55272692113281421383912775740866214158507918351917) (382637139595620391869821508741215161996936031705919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P06LogH4 = N3.frac (1591294060169263267868572) (14157294158257085719200273) := rfl
  have hInt19 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14157294158257085719200273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54662448513660055981403072677316451713848004529417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54784127755427897205625 : Int) * (1591294060169263267868572 : Int) * (54662448513660055981403072677316451713848004529417 : Int) = (87177657088766486072814723364251777808559117500 : Int) * 3861080224979205196145529 * 14157294158257085719200273 := rfl
  have hBridge23 : ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH4) = N3.frac (87177657088766486072814723364251777808559117500) (54662448513660055981403072677316451713848004529417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54662448513660055981403072677316451713848004529417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382637139595620391869821508741215161996936031705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54662448513660055981403072677316451713848004529417 + (87177657088766486072814723364251777808559117500 : Int) * 7) * (382637139595620391869821508741215161996936031705919 : Int) = (55272692113281421383912775740866214158507918351917 : Int) * 7 * 54662448513660055981403072677316451713848004529417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH4)) = N3.frac (55272692113281421383912775740866214158507918351917) (382637139595620391869821508741215161996936031705919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382637139595620391869821508741215161996936031705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382637139595620391869821508741215161996936031705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55272692113281421383912775740866214158507918351917 : Int) * 382637139595620391869821508741215161996936031705919 = (55272692113281421383912775740866214158507918351917 : Int) * 382637139595620391869821508741215161996936031705919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH4)) = q11EdgeS004G034082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 3 2 q11EdgeS004G034082P06LogH4 q11EdgeS004G034082P06LogH3 q11EdgeS004G034082P06LogH4_exact hBridge32
theorem q11EdgeS004G034082P06LogH2_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 2 4 = q11EdgeS004G034082P06LogH2 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH2 = N3.frac (1492533024165859734149326389181863831915162328746372275913357512211564351776) (7386963465176287636949959183306227063378533104698713171410823662566273430755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P06LogH3 = N3.frac (55272692113281421383912775740866214158507918351917) (382637139595620391869821508741215161996936031705919) := rfl
  have hInt19 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382637139595620391869821508741215161996936031705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1477392693035257527389991836661245412675706620939742634282164732513254686151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54784127755427897205625 : Int) * (55272692113281421383912775740866214158507918351917 : Int) * (1477392693035257527389991836661245412675706620939742634282164732513254686151 : Int) = (3028066226120441351866910504123683847891141561325928326238555939661933125 : Int) * 3861080224979205196145529 * 382637139595620391869821508741215161996936031705919 := rfl
  have hBridge23 : ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH3) = N3.frac (3028066226120441351866910504123683847891141561325928326238555939661933125) (1477392693035257527389991836661245412675706620939742634282164732513254686151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1477392693035257527389991836661245412675706620939742634282164732513254686151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7386963465176287636949959183306227063378533104698713171410823662566273430755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1477392693035257527389991836661245412675706620939742634282164732513254686151 + (3028066226120441351866910504123683847891141561325928326238555939661933125 : Int) * 5) * (7386963465176287636949959183306227063378533104698713171410823662566273430755 : Int) = (1492533024165859734149326389181863831915162328746372275913357512211564351776 : Int) * 5 * 1477392693035257527389991836661245412675706620939742634282164732513254686151 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH3)) = N3.frac (1492533024165859734149326389181863831915162328746372275913357512211564351776) (7386963465176287636949959183306227063378533104698713171410823662566273430755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7386963465176287636949959183306227063378533104698713171410823662566273430755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7386963465176287636949959183306227063378533104698713171410823662566273430755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1492533024165859734149326389181863831915162328746372275913357512211564351776 : Int) * 7386963465176287636949959183306227063378533104698713171410823662566273430755 = (1492533024165859734149326389181863831915162328746372275913357512211564351776 : Int) * 7386963465176287636949959183306227063378533104698713171410823662566273430755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH3)) = q11EdgeS004G034082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 2 3 q11EdgeS004G034082P06LogH3 q11EdgeS004G034082P06LogH2 q11EdgeS004G034082P06LogH3_exact hBridge32
theorem q11EdgeS004G034082P06LogH1_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 1 5 = q11EdgeS004G034082P06LogH1 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH1 = N3.frac (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293) (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P06LogH2 = N3.frac (1492533024165859734149326389181863831915162328746372275913357512211564351776) (7386963465176287636949959183306227063378533104698713171410823662566273430755) := rfl
  have hInt19 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7386963465176287636949959183306227063378533104698713171410823662566273430755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54784127755427897205625 : Int) * (1492533024165859734149326389181863831915162328746372275913357512211564351776 : Int) * (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) = (16353423975019522539078127025780056049012218020642064081793265513241322242037415068562962981188000 : Int) * 3861080224979205196145529 * 7386963465176287636949959183306227063378533104698713171410823662566273430755 := rfl
  have hBridge23 : ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH2) = N3.frac (16353423975019522539078127025780056049012218020642064081793265513241322242037415068562962981188000) (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 + (16353423975019522539078127025780056049012218020642064081793265513241322242037415068562962981188000 : Int) * 3) * (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) = (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293 : Int) * 3 * 5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH2)) = N3.frac (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293) (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293 : Int) * 5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 = (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293 : Int) * 5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH2)) = q11EdgeS004G034082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 1 4 q11EdgeS004G034082P06LogH2 q11EdgeS004G034082P06LogH1 q11EdgeS004G034082P06LogH2_exact hBridge32
theorem q11EdgeS004G034082P06LogH0_exact : hsum (q11EdgeS004G034082P06LogY ^ 2) 0 6 = q11EdgeS004G034082P06LogH0 := by
  have hBridge1 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt2 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge6 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge8 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P06LogH0 = N3.frac (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116) (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P06LogH1 = N3.frac (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293) (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879) := rfl
  have hInt19 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54784127755427897205625 : Int) * (1917797327844088181045810286791544445266579778439640447659663926795821565109481100646006256920144293 : Int) * (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) = (105064853817628765749438817597426751255076893328944417086247873096230550688444409787185280769802713240398547776746491248125 : Int) * 3861080224979205196145529 * 5704331711607205975520196479297293167652702681256995150733611983847740728602331056732329881816868879 := rfl
  have hBridge23 : ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH1) = N3.frac (105064853817628765749438817597426751255076893328944417086247873096230550688444409787185280769802713240398547776746491248125) (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 + (105064853817628765749438817597426751255076893328944417086247873096230550688444409787185280769802713240398547776746491248125 : Int) * 1) * (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) = (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116 : Int) * 1 * 22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH1)) = N3.frac (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116) (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116 : Int) * 22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 = (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116 : Int) * 22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P06LogY ^ 2) * q11EdgeS004G034082P06LogH1)) = q11EdgeS004G034082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 0 5 q11EdgeS004G034082P06LogH1 q11EdgeS004G034082P06LogH0 q11EdgeS004G034082P06LogH1_exact hBridge32
theorem q11EdgeS004G034082P06LogP0_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P06LogP0 := by
  have hBridge1 : q11EdgeS004G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P06LogP1_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P06LogP1 := by
  have hBridge1 : q11EdgeS004G034082P06LogP1 = N3.frac (54784127755427897205625) (3861080224979205196145529) := rfl
  have hBridge2 : q11EdgeS004G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt4 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge8 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge10 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54784127755427897205625 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1 * 3861080224979205196145529 := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogP0 * (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54784127755427897205625 : Int) * 3861080224979205196145529 = (54784127755427897205625 : Int) * 3861080224979205196145529 := rfl
  have hBridge19 : (q11EdgeS004G034082P06LogP0 * (q11EdgeS004G034082P06LogY ^ 2)) = q11EdgeS004G034082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 0 q11EdgeS004G034082P06LogP0 q11EdgeS004G034082P06LogP1 q11EdgeS004G034082P06LogP0_exact hBridge19
theorem q11EdgeS004G034082P06LogP2_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P06LogP2 := by
  have hBridge1 : q11EdgeS004G034082P06LogP2 = N3.frac (3001300653923045290383118105262331683531640625) (14907940503725469813109928911995395921958546689841) := rfl
  have hBridge2 : q11EdgeS004G034082P06LogP1 = N3.frac (54784127755427897205625) (3861080224979205196145529) := rfl
  have hBridge3 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt4 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge8 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge10 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge9.trans hBridge8
  have hInt11 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14907940503725469813109928911995395921958546689841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54784127755427897205625 : Int) * (54784127755427897205625 : Int) * (14907940503725469813109928911995395921958546689841 : Int) = (3001300653923045290383118105262331683531640625 : Int) * 3861080224979205196145529 * 3861080224979205196145529 := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogP1 * (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (3001300653923045290383118105262331683531640625) (14907940503725469813109928911995395921958546689841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14907940503725469813109928911995395921958546689841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14907940503725469813109928911995395921958546689841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3001300653923045290383118105262331683531640625 : Int) * 14907940503725469813109928911995395921958546689841 = (3001300653923045290383118105262331683531640625 : Int) * 14907940503725469813109928911995395921958546689841 := rfl
  have hBridge19 : (q11EdgeS004G034082P06LogP1 * (q11EdgeS004G034082P06LogY ^ 2)) = q11EdgeS004G034082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 1 q11EdgeS004G034082P06LogP1 q11EdgeS004G034082P06LogP2 q11EdgeS004G034082P06LogP1_exact hBridge19
theorem q11EdgeS004G034082P06LogP3_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P06LogP3 := by
  have hBridge1 : q11EdgeS004G034082P06LogP3 = N3.frac (164423638456969403290053971447490369662697725919703137729709228515625) (57560754274100942625584097532256314779572985231418544192811612955061870889) := rfl
  have hBridge2 : q11EdgeS004G034082P06LogP2 = N3.frac (3001300653923045290383118105262331683531640625) (14907940503725469813109928911995395921958546689841) := rfl
  have hBridge3 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt4 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge8 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge10 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge9.trans hBridge8
  have hInt11 : (14907940503725469813109928911995395921958546689841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57560754274100942625584097532256314779572985231418544192811612955061870889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3001300653923045290383118105262331683531640625 : Int) * (54784127755427897205625 : Int) * (57560754274100942625584097532256314779572985231418544192811612955061870889 : Int) = (164423638456969403290053971447490369662697725919703137729709228515625 : Int) * 14907940503725469813109928911995395921958546689841 * 3861080224979205196145529 := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogP2 * (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (164423638456969403290053971447490369662697725919703137729709228515625) (57560754274100942625584097532256314779572985231418544192811612955061870889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57560754274100942625584097532256314779572985231418544192811612955061870889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57560754274100942625584097532256314779572985231418544192811612955061870889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164423638456969403290053971447490369662697725919703137729709228515625 : Int) * 57560754274100942625584097532256314779572985231418544192811612955061870889 = (164423638456969403290053971447490369662697725919703137729709228515625 : Int) * 57560754274100942625584097532256314779572985231418544192811612955061870889 := rfl
  have hBridge19 : (q11EdgeS004G034082P06LogP2 * (q11EdgeS004G034082P06LogY ^ 2)) = q11EdgeS004G034082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 2 q11EdgeS004G034082P06LogP2 q11EdgeS004G034082P06LogP3 q11EdgeS004G034082P06LogP2_exact hBridge19
theorem q11EdgeS004G034082P06LogP4_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P06LogP4 := by
  have hBridge1 : q11EdgeS004G034082P06LogP4 = N3.frac (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625) (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281) := rfl
  have hBridge2 : q11EdgeS004G034082P06LogP3 = N3.frac (164423638456969403290053971447490369662697725919703137729709228515625) (57560754274100942625584097532256314779572985231418544192811612955061870889) := rfl
  have hBridge3 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt4 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge8 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge10 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge9.trans hBridge8
  have hInt11 : (57560754274100942625584097532256314779572985231418544192811612955061870889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164423638456969403290053971447490369662697725919703137729709228515625 : Int) * (54784127755427897205625 : Int) * (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 : Int) = (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625 : Int) * 57560754274100942625584097532256314779572985231418544192811612955061870889 * 3861080224979205196145529 := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogP3 * (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625) (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625 : Int) * 222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 = (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625 : Int) * 222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 := rfl
  have hBridge19 : (q11EdgeS004G034082P06LogP3 * (q11EdgeS004G034082P06LogY ^ 2)) = q11EdgeS004G034082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 3 q11EdgeS004G034082P06LogP3 q11EdgeS004G034082P06LogP4 q11EdgeS004G034082P06LogP3_exact hBridge19
theorem q11EdgeS004G034082P06LogP5_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P06LogP5 := by
  have hBridge1 : q11EdgeS004G034082P06LogP5 = N3.frac (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625) (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649) := rfl
  have hBridge2 : q11EdgeS004G034082P06LogP4 = N3.frac (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625) (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281) := rfl
  have hBridge3 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt4 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge8 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge10 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge9.trans hBridge8
  have hInt11 : (222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9007805615238899275402866587098372461471223140330758199778834139766576099097485504150390625 : Int) * (54784127755427897205625 : Int) * (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 : Int) = (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625 : Int) * 222246690062618414630657005686907526012442961607415395483127739630431456958532378833727138252605281 * 3861080224979205196145529 := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogP4 * (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625) (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625 : Int) * 858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 = (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625 : Int) * 858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 := rfl
  have hBridge19 : (q11EdgeS004G034082P06LogP4 * (q11EdgeS004G034082P06LogY ^ 2)) = q11EdgeS004G034082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 4 q11EdgeS004G034082P06LogP4 q11EdgeS004G034082P06LogP5 q11EdgeS004G034082P06LogP4_exact hBridge19
theorem q11EdgeS004G034082P06LogP6_exact : (q11EdgeS004G034082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P06LogP6 := by
  have hBridge1 : q11EdgeS004G034082P06LogP6 = N3.frac (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625) (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321) := rfl
  have hBridge2 : q11EdgeS004G034082P06LogP5 = N3.frac (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625) (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649) := rfl
  have hBridge3 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hInt4 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge8 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge10 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge9.trans hBridge8
  have hInt11 : (858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (493484773621308647600821481117563795590547378029241539530795830929850549513312654661213309864844193363189697265625 : Int) * (54784127755427897205625 : Int) * (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 : Int) = (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625 : Int) * 858112300067858396124122884314518740528615379013882109265717920300119135117214255174902359107192459329517872395003469938649 * 3861080224979205196145529 := rfl
  have hBridge15 : (q11EdgeS004G034082P06LogP5 * (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625) (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625 : Int) * 3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 = (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625 : Int) * 3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 := rfl
  have hBridge19 : (q11EdgeS004G034082P06LogP5 * (q11EdgeS004G034082P06LogY ^ 2)) = q11EdgeS004G034082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06LogY ^ 2) 5 q11EdgeS004G034082P06LogP5 q11EdgeS004G034082P06LogP6 q11EdgeS004G034082P06LogP5_exact hBridge19
def q11EdgeS004G034082P06LogPositive : QI := ⟨((498933274649 : Rat) / 1099511627776), ((498933274655 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P06LogPositive_exact : logPos q11EdgeS004G034082P06LogArgument q11EdgeS004G034082P06LogK = q11EdgeS004G034082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P06LogArgument q11EdgeS004G034082P06LogK q11EdgeS004G034082P06LogDown q11EdgeS004G034082P06LogUp q11EdgeS004G034082P06LogY q11EdgeS004G034082P06LogH0 q11EdgeS004G034082P06LogP6 q11EdgeS004G034082P06LogPositive
    q11EdgeS004G034082P06LogDown_exact q11EdgeS004G034082P06LogUp_exact q11EdgeS004G034082P06LogY_exact q11EdgeS004G034082P06LogH0_exact q11EdgeS004G034082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P06LogDown = N3.frac (865451533451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P06LogUp = N3.frac (216362883363) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G034082P06LogY = N3.frac (-234060094325) (1964963161227) := rfl
  have hBridge7 : q11EdgeS004G034082P06LogH0 = N3.frac (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116) (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991) := rfl
  have hBridge8 : q11EdgeS004G034082P06LogP6 = N3.frac (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625) (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (865451533451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865451533450 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1964963161227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964963161226 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-234060094325 : Int) * 1 < (0 : Int) * 1964963161227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234060094324 rfl
  have hBridge16 : q11EdgeS004G034082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082P06LogY) = N3.frac (234060094325) (1964963161227) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-234060094325) (1964963161227))
  have hInt18 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-234060094325 : Int) * (22129947222225994266268592848336741091489538288018585221573007827465955018696943625943012497854409169364690605915168886340116 : Int) * (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) = (-5179737534241487954429736007866718039237144786444329074314429236970644757402413763677429022322456870298644383544945832485072754991441700 : Int) * 1964963161227 * 22024882368408365500519154030739314340234461394689640804486759954369724468008499216155827217084606456124292058138422395091991 := rfl
  have hBridge22 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0) = N3.frac (-5179737534241487954429736007866718039237144786444329074314429236970644757402413763677429022322456870298644383544945832485072754991441700) (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5179737534241487954429736007866718039237144786444329074314429236970644757402413763677429022322456870298644383544945832485072754991441700 : Int) * (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) = (-10359475068482975908859472015733436078474289572888658148628858473941289514804827527354858044644913740597288767089891664970145509982883400 : Int) * 1 * 43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) = N3.frac (-10359475068482975908859472015733436078474289572888658148628858473941289514804827527354858044644913740597288767089891664970145509982883400) (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6510395394353548721561368077012076109211175451318002256109438004254556228495754171981713970396359455956421255705786103809016479864227063200827462046810407303867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234060094325 : Int) * (27035132883428187696100721946756974524219932478575112547130884532785713457281556541753723399608509878742131566065890212118625640869140625 : Int) * (6510395394353548721561368077012076109211175451318002256109438004254556228495754171981713970396359455956421255705786103809016479864227063200827462046810407303867 : Int) = (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * 1964963161227 * 3313240432603429934410047436966170858925255274209168397159562208250140119152581082375863465206734453050894899124896602429313915831103361996905650321 := rfl
  have hBridge32 : ((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) = N3.frac (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125) (6510395394353548721561368077012076109211175451318002256109438004254556228495754171981713970396359455956421255705786103809016479864227063200827462046810407303867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1964963161227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-234060094325 : Int) * (-234060094325 : Int) * (3861080224979205196145529 : Int) = (54784127755427897205625 : Int) * 1964963161227 * 1964963161227 := rfl
  have hBridge37 : (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) = N3.frac (54784127755427897205625) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082P06LogY ^ 2) = (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogY) := pow_two q11EdgeS004G034082P06LogY
  have hBridge39 : (q11EdgeS004G034082P06LogY ^ 2) = N3.frac (54784127755427897205625) (3861080224979205196145529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3861080224979205196145529 - (54784127755427897205625 : Int) * 1) * (3861080224979205196145529 : Int) = (3806296097223777298939904 : Int) * 1 * 3861080224979205196145529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2)) = N3.frac (3806296097223777298939904) (3861080224979205196145529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6510395394353548721561368077012076109211175451318002256109438004254556228495754171981713970396359455956421255705786103809016479864227063200827462046810407303867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3861080224979205196145529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6418020641113466766602474331431356456201407181396103367332967510580356284511958983493417385375733574169049318512305745166825098331166556124270716597704423636992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3806296097223777298939904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * 3861080224979205196145529 * (6418020641113466766602474331431356456201407181396103367332967510580356284511958983493417385375733574169049318512305745166825098331166556124270716597704423636992 : Int) = (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * 6510395394353548721561368077012076109211175451318002256109438004254556228495754171981713970396359455956421255705786103809016479864227063200827462046810407303867 * (3806296097223777298939904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))) = N3.frac (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125) (6418020641113466766602474331431356456201407181396103367332967510580356284511958983493417385375733574169049318512305745166825098331166556124270716597704423636992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6418020641113466766602474331431356456201407181396103367332967510580356284511958983493417385375733574169049318512305745166825098331166556124270716597704423636992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * (3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 : Int) = (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * 1 * 6418020641113466766602474331431356456201407181396103367332967510580356284511958983493417385375733574169049318512305745166825098331166556124270716597704423636992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2)))) = N3.frac (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125) (3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G034082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G034082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((216362883363 : Int) * 1099511627776 - (865451533451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G034082P06LogUp - q11EdgeS004G034082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865451533451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (865451533451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (865451533451 : Int) = (1 : Int) * 1099511627776 * (865451533451 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082P06LogUp - q11EdgeS004G034082P06LogDown) / q11EdgeS004G034082P06LogDown) = N3.frac (1) (865451533451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10359475068482975908859472015733436078474289572888658148628858473941289514804827527354858044644913740597288767089891664970145509982883400 : Int) * 3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 - (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * 43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957) * (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) = (-59146844284167905516110226661223497088729660874804034303788742314582623114824290850023967195940310823705499234048508802350547337999227998604008664858535446681025 : Int) * 43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 * 3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) = N3.frac (-59146844284167905516110226661223497088729660874804034303788742314582623114824290850023967195940310823705499234048508802350547337999227998604008664858535446681025) (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59146844284167905516110226661223497088729660874804034303788742314582623114824290850023967195940310823705499234048508802350547337999227998604008664858535446681025 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192) * (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 : Int) = (53465615670261564469545757345362314395491907164398529857474165593067862290984259613171216123981374534240139538678904738427208602356846954807293883981943165173895537988461330507 : Int) * 247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogK : Rat) * L2.lo)) = N3.frac (53465615670261564469545757345362314395491907164398529857474165593067862290984259613171216123981374534240139538678904738427208602356846954807293883981943165173895537988461330507) (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10359475068482975908859472015733436078474289572888658148628858473941289514804827527354858044644913740597288767089891664970145509982883400 : Int) * 3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 + (6327845752784110841513139413558535084990539392980421884378945841864507646823742982245697299832327490291077626704942232213579775591194629669189453125 : Int) * 43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957) * (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) = (-59146844283193417270181473591630473619041646471715491237269757344388265455177156672413110776674473439531320800543682847837986234238336713162964691889480270899775 : Int) * 43278082484280516710372163013905262237937561098475047945733435285205044062998951448881505839119774284745202396987084542210571404829432957 * 3209010320556733383301237165715678228100703590698051683666483755290178142255979491746708692687866787084524659256152872583412549165583278062135358298852211818496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) = N3.frac (-59146844283193417270181473591630473619041646471715491237269757344388265455177156672413110776674473439531320800543682847837986234238336713162964691889480270899775) (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865451533451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59146844283193417270181473591630473619041646471715491237269757344388265455177156672413110776674473439531320800543682847837986234238336713162964691889480270899775 : Int) * 865451533451 + (1 : Int) * 247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192) * (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) = (-59146844282907908740665582002467931624852584489680170002723142816799467369109411755567308085876028050693045009726583426160479156540009874282890158500363484817983 : Int) * 247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 * 865451533451 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogUp - q11EdgeS004G034082P06LogDown) / q11EdgeS004G034082P06LogDown)) = N3.frac (-59146844282907908740665582002467931624852584489680170002723142816799467369109411755567308085876028050693045009726583426160479156540009874282890158500363484817983) (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59146844282907908740665582002467931624852584489680170002723142816799467369109411755567308085876028050693045009726583426160479156540009874282890158500363484817983 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192) * (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 : Int) = (53465615670862377751411706238641596934092481489427889448304660318422488815602979831645605594567194347909797624339310430907093980346588230361016872417651151182456873832983625653 : Int) * 247093794682868470514195261760107223563754176483749979642319249157343716953710420864496569336965742605508398762723771188922766285749912410784422589011620310024192 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogUp - q11EdgeS004G034082P06LogDown) / q11EdgeS004G034082P06LogDown)) + ((q11EdgeS004G034082P06LogK : Rat) * L2.hi)) = N3.frac (53465615670862377751411706238641596934092481489427889448304660318422488815602979831645605594567194347909797624339310430907093980346588230361016872417651151182456873832983625653) (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (498933274649 : Int) * 117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 ≤ (53465615670261564469545757345362314395491907164398529857474165593067862290984259613171216123981374534240139538678904738427208602356846954807293883981943165173895537988461330507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3588623044327629396478284285149569061696390811242082575362092764737616741584102594603280291364670230341533664354708680312290579686479323359657550470119572676362211382297362432 rfl
  have hInt115 : (53465615670261564469545757345362314395491907164398529857474165593067862290984259613171216123981374534240139538678904738427208602356846954807293883981943165173895537988461330507 : Int) * 1099511627776 < ((498933274649 : Int)+1) * 117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114234879821877810416275041062801949742736562300287257998100989146990153564865034551629596170124884463599772813537104211134188400258661711140666025985769323323637788617702637567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogK : Rat) * L2.lo))) = N3.frac (498933274649) 1099511627776 := root129_rdn_cert (498933274649 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((498933274655 : Int)-1) * 117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 < (53465615670862377751411706238641596934092481489427889448304660318422488815602979831645605594567194347909797624339310430907093980346588230361016872417651151182456873832983625653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75072298247170600609041308139523004241035287958469958882094152142173570386036731035048513615275674466467708165990898314481368193129292902794551287466582539024086600484260937727 rfl
  have hInt119 : (53465615670862377751411706238641596934092481489427889448304660318422488815602979831645605594567194347909797624339310430907093980346588230361016872417651151182456873832983625653 : Int) * 1099511627776 ≤ (498933274655 : Int) * 117823502866205439812753325347951518804432953111529340573463081911727770306449137146232876461489554693941306477891812891446478979945141034500323576455888896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42751204619034839203712017208428514563397665153059381691368929769554199920412406111184362846213880227473598311900914576965110786815848131705772288989306356975913399515739062272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogUp - q11EdgeS004G034082P06LogDown) / q11EdgeS004G034082P06LogDown)) + ((q11EdgeS004G034082P06LogK : Rat) * L2.hi))) = N3.frac (498933274655) 1099511627776 := root129_rup_cert (498933274655 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082P06LogPositive.lo = N3.frac (498933274649) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G034082P06LogPositive.hi = N3.frac (498933274655) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (498933274649 : Int) * 1099511627776 = (498933274649 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogK : Rat) * L2.lo))) = q11EdgeS004G034082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (498933274655 : Int) * 1099511627776 = (498933274655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082P06LogY * q11EdgeS004G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P06LogY) * q11EdgeS004G034082P06LogP6) / ((1 : Rat) - (q11EdgeS004G034082P06LogY ^ 2))))) + ((q11EdgeS004G034082P06LogUp - q11EdgeS004G034082P06LogDown) / q11EdgeS004G034082P06LogDown)) + ((q11EdgeS004G034082P06LogK : Rat) * L2.hi))) = q11EdgeS004G034082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082P06LogValue : QI := ⟨((498933274649 : Rat) / 1099511627776), ((498933274655 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P06LogValue_exact : logI q11EdgeS004G034082P06LogArgument = q11EdgeS004G034082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P06LogArgument q11EdgeS004G034082P06LogK q11EdgeS004G034082P06LogPositive q11EdgeS004G034082P06LogValue q11EdgeS004G034082P06LogK_exact q11EdgeS004G034082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P06LogArgument = N3.frac (111420182192299036386691454862594550093521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (111420182192299036386691454862594550093521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111420182192299036386691454862594550093520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P06LogPositive.lo = N3.frac (498933274649) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082P06LogPositive.hi = N3.frac (498933274655) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G034082P06LogValue.lo = N3.frac (498933274649) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082P06LogValue.hi = N3.frac (498933274655) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (498933274649 : Int) * 1099511627776 = (498933274649 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082P06LogPositive.lo = q11EdgeS004G034082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (498933274655 : Int) * 1099511627776 = (498933274655 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G034082P06LogPositive.hi = q11EdgeS004G034082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P06AtanMagnitude : Rat := ((68440608651815181763 : Rat) / 87726297830000000000)
def q11EdgeS004G034082P06AtanReduced : Rat := ((68440608651815181763 : Rat) / 87726297830000000000)
def q11EdgeS004G034082P06AtanRatio : Rat := ((10583541117260727052 : Rat) / 556227017275445545289)
def q11EdgeS004G034082P06AtanDown : Rat := ((10460411091 : Rat) / 549755813888)
def q11EdgeS004G034082P06AtanUp : Rat := ((20920822183 : Rat) / 1099511627776)
def q11EdgeS004G034082P06AtanIndex : Nat := 3
theorem q11EdgeS004G034082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P06AtanArgument = q11EdgeS004G034082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P06AtanArgument = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (0 : Int) * 87726297830000000000 ≤ (68440608651815181763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68440608651815181763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P06AtanMagnitude = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (68440608651815181763 : Int) * 87726297830000000000 = (68440608651815181763 : Int) * 87726297830000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P06AtanArgument = q11EdgeS004G034082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P06AtanMagnitude = q11EdgeS004G034082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P06AtanMagnitude = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (68440608651815181763 : Int) * 1 ≤ (1 : Int) * 87726297830000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19285689178184818237 rfl
  have hBridge6 : q11EdgeS004G034082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P06AtanReduced = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (68440608651815181763 : Int) * 87726297830000000000 = (68440608651815181763 : Int) * 87726297830000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P06AtanMagnitude = q11EdgeS004G034082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P06AtanIndex_exact : atIdx q11EdgeS004G034082P06AtanReduced = q11EdgeS004G034082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P06AtanReduced = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt12 : (1 : Int) * 87726297830000000000 ≤ (68440608651815181763 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459798571384521454104 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt24 : (3 : Int) * 87726297830000000000 ≤ (68440608651815181763 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284345975724521454104 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt36 : (5 : Int) * 87726297830000000000 ≤ (68440608651815181763 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108893380064521454104 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P06AtanIndex]
theorem q11EdgeS004G034082P06AtanRatio_exact : (q11EdgeS004G034082P06AtanReduced - (q11EdgeS004G034082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P06AtanReduced * ((q11EdgeS004G034082P06AtanIndex : Rat) / 4)) = q11EdgeS004G034082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P06AtanReduced = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68440608651815181763 : Int) * 4 - (3 : Int) * 87726297830000000000) * (87726297830000000000 : Int) = (2645885279315181763 : Int) * 87726297830000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P06AtanReduced - ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2645885279315181763) (87726297830000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350905191320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68440608651815181763 : Int) * (3 : Int) * (350905191320000000000 : Int) = (205321825955445545289 : Int) * 87726297830000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P06AtanReduced * ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (205321825955445545289) (350905191320000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (350905191320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350905191320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 350905191320000000000 + (205321825955445545289 : Int) * 1) * (350905191320000000000 : Int) = (556227017275445545289 : Int) * 1 * 350905191320000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P06AtanReduced * ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (556227017275445545289) (350905191320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (350905191320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556227017275445545289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (556227017275445545289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2645885279315181763 : Int) * 350905191320000000000 * (556227017275445545289 : Int) = (10583541117260727052 : Int) * 87726297830000000000 * (556227017275445545289 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P06AtanReduced - ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P06AtanReduced * ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10583541117260727052) (556227017275445545289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P06AtanRatio = N3.frac (10583541117260727052) (556227017275445545289) := rfl
  have hInt35 : (556227017275445545289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556227017275445545289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10583541117260727052 : Int) * 556227017275445545289 = (10583541117260727052 : Int) * 556227017275445545289 := rfl
  have hBridge38 : ((q11EdgeS004G034082P06AtanReduced - ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P06AtanReduced * ((q11EdgeS004G034082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P06AtanDown_exact : rdn q11EdgeS004G034082P06AtanRatio = q11EdgeS004G034082P06AtanDown := by
  have hBridge1 : q11EdgeS004G034082P06AtanRatio = N3.frac (10583541117260727052) (556227017275445545289) := rfl
  have hInt2 : 0 < (556227017275445545289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20920822182 : Int) * 556227017275445545289 ≤ (10583541117260727052 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229729323326560995754 rfl
  have hInt4 : (10583541117260727052 : Int) * 1099511627776 < ((20920822182 : Int)+1) * 556227017275445545289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326497693948884549534 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P06AtanRatio) = N3.frac (20920822182) 1099511627776 := root129_rdn_cert (20920822182 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20920822182 : Int) * 549755813888 = (10460411091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P06AtanRatio) = q11EdgeS004G034082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P06AtanUp_exact : rup q11EdgeS004G034082P06AtanRatio = q11EdgeS004G034082P06AtanUp := by
  have hBridge1 : q11EdgeS004G034082P06AtanRatio = N3.frac (10583541117260727052) (556227017275445545289) := rfl
  have hInt2 : 0 < (556227017275445545289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20920822183 : Int)-1) * 556227017275445545289 < (10583541117260727052 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229729323326560995753 rfl
  have hInt4 : (10583541117260727052 : Int) * 1099511627776 ≤ (20920822183 : Int) * 556227017275445545289 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326497693948884549535 rfl
  have hBridge5 : (rup q11EdgeS004G034082P06AtanRatio) = N3.frac (20920822183) 1099511627776 := root129_rup_cert (20920822183 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P06AtanUp = N3.frac (20920822183) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20920822183 : Int) * 1099511627776 = (20920822183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P06AtanRatio) = q11EdgeS004G034082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P06AtanH0 : Rat := ((970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G034082P06AtanH1 : Rat := ((3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G034082P06AtanH2 : Rat := ((2125188312115725761650014628015950719898241039000621660181014217634826613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G034082P06AtanH3 : Rat := ((1004499525316111979596647787722239343172900864631 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G034082P06AtanH4 : Rat := ((3323561222138495788149455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G034082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P06AtanP1 : Rat := ((109420200192715810281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G034082P06AtanP2 : Rat := ((11972780210214005045357535932262385298961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G034082P06AtanP3 : Rat := ((1310064007465002514391744147945636346424890724587091542418041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G034082P06AtanP4 : Rat := ((143347465962092114843839515327748455481264078101901707485373085578414853347679521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G034082P06AtanP5 : Rat := ((15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G034082P06AtanP6 : Rat := ((1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G034082P06AtanH6_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 6 0 = q11EdgeS004G034082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P06AtanH5_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 5 1 = q11EdgeS004G034082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-109420200192715810281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH6)) = q11EdgeS004G034082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P06AtanDown ^ 2) 5 0 q11EdgeS004G034082P06AtanH6 q11EdgeS004G034082P06AtanH5 q11EdgeS004G034082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63d6199442bed575 : q11EdgeS004G034082P06AtanH4 = N3.frac (3323561222138495788149455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanH4_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 4 2 = q11EdgeS004G034082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH4 = N3.frac (3323561222138495788149455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63d6199442bed575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109420200192715810281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-109420200192715810281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH5) = N3.frac (-109420200192715810281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-109420200192715810281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323561222138495788149455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH5)) = N3.frac (3323561222138495788149455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323561222138495788149455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323561222138495788149455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH5)) = q11EdgeS004G034082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P06AtanDown ^ 2) 4 1 q11EdgeS004G034082P06AtanH5 q11EdgeS004G034082P06AtanH4 q11EdgeS004G034082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_354ca3692a2819eb : q11EdgeS004G034082P06AtanH3 = N3.frac (1004499525316111979596647787722239343172900864631) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanH3_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 3 3 = q11EdgeS004G034082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH3 = N3.frac (1004499525316111979596647787722239343172900864631) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_354ca3692a2819eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P06AtanH4 = N3.frac (3323561222138495788149455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63d6199442bed575
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109420200192715810281 : Int) * (3323561222138495788149455 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-40407192697682381197933538600747548650394095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH4) = N3.frac (-40407192697682381197933538600747548650394095) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-40407192697682381197933538600747548650394095 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004499525316111979596647787722239343172900864631 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH4)) = N3.frac (1004499525316111979596647787722239343172900864631) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004499525316111979596647787722239343172900864631 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004499525316111979596647787722239343172900864631 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH4)) = q11EdgeS004G034082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P06AtanDown ^ 2) 3 2 q11EdgeS004G034082P06AtanH4 q11EdgeS004G034082P06AtanH3 q11EdgeS004G034082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee9ab505dbac879c : q11EdgeS004G034082P06AtanH2 = N3.frac (2125188312115725761650014628015950719898241039000621660181014217634826613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanH2_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 2 4 = q11EdgeS004G034082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH2 = N3.frac (2125188312115725761650014628015950719898241039000621660181014217634826613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee9ab505dbac879c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P06AtanH3 = N3.frac (1004499525316111979596647787722239343172900864631) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_354ca3692a2819eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-109420200192715810281 : Int) * (1004499525316111979596647787722239343172900864631 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-109912539153576975978035513074623891340104885571479761808648659071311 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH3) = N3.frac (-109912539153576975978035513074623891340104885571479761808648659071311) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-109912539153576975978035513074623891340104885571479761808648659071311 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125188312115725761650014628015950719898241039000621660181014217634826613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH3)) = N3.frac (2125188312115725761650014628015950719898241039000621660181014217634826613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125188312115725761650014628015950719898241039000621660181014217634826613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125188312115725761650014628015950719898241039000621660181014217634826613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH3)) = q11EdgeS004G034082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P06AtanDown ^ 2) 2 3 q11EdgeS004G034082P06AtanH3 q11EdgeS004G034082P06AtanH2 q11EdgeS004G034082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c194d20db9b1f92 : q11EdgeS004G034082P06AtanH1 = N3.frac (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanH1_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 1 5 = q11EdgeS004G034082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH1 = N3.frac (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c194d20db9b1f92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P06AtanH2 = N3.frac (2125188312115725761650014628015950719898241039000621660181014217634826613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee9ab505dbac879c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-109420200192715810281 : Int) * (2125188312115725761650014628015950719898241039000621660181014217634826613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-232538530558922523553989750199199375535006260513410613878990737600949843043659490089237808253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH2) = N3.frac (-232538530558922523553989750199199375535006260513410613878990737600949843043659490089237808253) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-232538530558922523553989750199199375535006260513410613878990737600949843043659490089237808253 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH2)) = N3.frac (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH2)) = q11EdgeS004G034082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P06AtanDown ^ 2) 1 4 q11EdgeS004G034082P06AtanH2 q11EdgeS004G034082P06AtanH1 q11EdgeS004G034082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e1e32625923e66b : q11EdgeS004G034082P06AtanH0 = N3.frac (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanH0_exact : hsum (-q11EdgeS004G034082P06AtanDown ^ 2) 0 6 = q11EdgeS004G034082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge8 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (-109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P06AtanH0 = N3.frac (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0e1e32625923e66b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P06AtanH1 = N3.frac (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c194d20db9b1f92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-109420200192715810281 : Int) * (3211626637648754411031226143543455386725118579293894597961531070801082284945660473712702612632201 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-117138943211928489066814085954669756050822547119119747904100256118544591670666436826932182886998581418666760649152827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH1) = N3.frac (-117138943211928489066814085954669756050822547119119747904100256118544591670666436826932182886998581418666760649152827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-117138943211928489066814085954669756050822547119119747904100256118544591670666436826932182886998581418666760649152827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH1)) = N3.frac (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P06AtanDown ^ 2)) * q11EdgeS004G034082P06AtanH1)) = q11EdgeS004G034082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P06AtanDown ^ 2) 0 5 q11EdgeS004G034082P06AtanH1 q11EdgeS004G034082P06AtanH0 q11EdgeS004G034082P06AtanH1_exact hBridge33
theorem q11EdgeS004G034082P06AtanP0_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_727a0cff50eabca1 : q11EdgeS004G034082P06AtanP1 = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanP1_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP1 = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_727a0cff50eabca1
  have hBridge2 : q11EdgeS004G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge10 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (109420200192715810281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06AtanP0 * (q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109420200192715810281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (109420200192715810281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P06AtanP0 * (q11EdgeS004G034082P06AtanDown ^ 2)) = q11EdgeS004G034082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06AtanDown ^ 2) 0 q11EdgeS004G034082P06AtanP0 q11EdgeS004G034082P06AtanP1 q11EdgeS004G034082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6662861637cdd18b : q11EdgeS004G034082P06AtanP2 = N3.frac (11972780210214005045357535932262385298961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanP2_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP2 = N3.frac (11972780210214005045357535932262385298961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6662861637cdd18b
  have hBridge2 : q11EdgeS004G034082P06AtanP1 = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_727a0cff50eabca1
  have hBridge3 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge10 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109420200192715810281 : Int) * (109420200192715810281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11972780210214005045357535932262385298961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06AtanP1 * (q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (11972780210214005045357535932262385298961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11972780210214005045357535932262385298961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11972780210214005045357535932262385298961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P06AtanP1 * (q11EdgeS004G034082P06AtanDown ^ 2)) = q11EdgeS004G034082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06AtanDown ^ 2) 1 q11EdgeS004G034082P06AtanP1 q11EdgeS004G034082P06AtanP2 q11EdgeS004G034082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c8fa17179baf87ed : q11EdgeS004G034082P06AtanP3 = N3.frac (1310064007465002514391744147945636346424890724587091542418041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanP3_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP3 = N3.frac (1310064007465002514391744147945636346424890724587091542418041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8fa17179baf87ed
  have hBridge2 : q11EdgeS004G034082P06AtanP2 = N3.frac (11972780210214005045357535932262385298961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6662861637cdd18b
  have hBridge3 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge10 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11972780210214005045357535932262385298961 : Int) * (109420200192715810281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1310064007465002514391744147945636346424890724587091542418041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06AtanP2 * (q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (1310064007465002514391744147945636346424890724587091542418041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1310064007465002514391744147945636346424890724587091542418041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1310064007465002514391744147945636346424890724587091542418041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P06AtanP2 * (q11EdgeS004G034082P06AtanDown ^ 2)) = q11EdgeS004G034082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06AtanDown ^ 2) 2 q11EdgeS004G034082P06AtanP2 q11EdgeS004G034082P06AtanP3 q11EdgeS004G034082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e554eabc4d153c64 : q11EdgeS004G034082P06AtanP4 = N3.frac (143347465962092114843839515327748455481264078101901707485373085578414853347679521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanP4_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP4 = N3.frac (143347465962092114843839515327748455481264078101901707485373085578414853347679521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e554eabc4d153c64
  have hBridge2 : q11EdgeS004G034082P06AtanP3 = N3.frac (1310064007465002514391744147945636346424890724587091542418041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8fa17179baf87ed
  have hBridge3 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge10 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1310064007465002514391744147945636346424890724587091542418041 : Int) * (109420200192715810281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (143347465962092114843839515327748455481264078101901707485373085578414853347679521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06AtanP3 * (q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (143347465962092114843839515327748455481264078101901707485373085578414853347679521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143347465962092114843839515327748455481264078101901707485373085578414853347679521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (143347465962092114843839515327748455481264078101901707485373085578414853347679521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P06AtanP3 * (q11EdgeS004G034082P06AtanDown ^ 2)) = q11EdgeS004G034082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06AtanDown ^ 2) 3 q11EdgeS004G034082P06AtanP3 q11EdgeS004G034082P06AtanP4 q11EdgeS004G034082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d24fe1ee0016d2df : q11EdgeS004G034082P06AtanP5 = N3.frac (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanP5_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP5 = N3.frac (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d24fe1ee0016d2df
  have hBridge2 : q11EdgeS004G034082P06AtanP4 = N3.frac (143347465962092114843839515327748455481264078101901707485373085578414853347679521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e554eabc4d153c64
  have hBridge3 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge10 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143347465962092114843839515327748455481264078101901707485373085578414853347679521 : Int) * (109420200192715810281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06AtanP4 * (q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P06AtanP4 * (q11EdgeS004G034082P06AtanDown ^ 2)) = q11EdgeS004G034082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06AtanDown ^ 2) 4 q11EdgeS004G034082P06AtanP4 q11EdgeS004G034082P06AtanP5 q11EdgeS004G034082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3c8a2cd515c4e242 : q11EdgeS004G034082P06AtanP6 = N3.frac (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanP6_exact : (q11EdgeS004G034082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P06AtanP6 = N3.frac (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c8a2cd515c4e242
  have hBridge2 : q11EdgeS004G034082P06AtanP5 = N3.frac (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d24fe1ee0016d2df
  have hBridge3 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10460411091 : Int) * (10460411091 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109420200192715810281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P06AtanDown ^ 2) = (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanDown) := pow_two q11EdgeS004G034082P06AtanDown
  have hBridge10 : (q11EdgeS004G034082P06AtanDown ^ 2) = N3.frac (109420200192715810281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15685108422690634679248537677156741525964374560143767838937476143668386079107136750188044300624955401 : Int) * (109420200192715810281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P06AtanP5 * (q11EdgeS004G034082P06AtanDown ^ 2)) = N3.frac (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P06AtanP5 * (q11EdgeS004G034082P06AtanDown ^ 2)) = q11EdgeS004G034082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P06AtanDown ^ 2) 5 q11EdgeS004G034082P06AtanP5 q11EdgeS004G034082P06AtanP6 q11EdgeS004G034082P06AtanP5_exact hBridge19
def q11EdgeS004G034082P06AtanSeries : QI := ⟨((3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857 : Rat) / (385 * 2 ^ 507)), ((3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS004G034082P06AtanShifted : QI := ⟨((10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Rat) / (36716461181640625 * 2 ^ 507)), ((10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G034082P06AtanPositive : QI := ⟨((10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Rat) / (36716461181640625 * 2 ^ 507)), ((10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G034082P06AtanValue : QI := ⟨((364227624801 : Rat) / 549755813888), ((182113812401 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_283fb04fcb3d136f : q11EdgeS004G034082P06AtanSeries.lo = N3.frac (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f54ee8f67044b4a : q11EdgeS004G034082P06AtanSeries.hi = N3.frac (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanSeries_exact : atser q11EdgeS004G034082P06AtanRatio = q11EdgeS004G034082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P06AtanRatio q11EdgeS004G034082P06AtanDown q11EdgeS004G034082P06AtanUp q11EdgeS004G034082P06AtanH0 q11EdgeS004G034082P06AtanP6 q11EdgeS004G034082P06AtanSeries
    q11EdgeS004G034082P06AtanDown_exact q11EdgeS004G034082P06AtanUp_exact q11EdgeS004G034082P06AtanH0_exact q11EdgeS004G034082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P06AtanDown = N3.frac (10460411091) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082P06AtanUp = N3.frac (20920822183) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P06AtanH0 = N3.frac (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0e1e32625923e66b
  have hBridge7 : q11EdgeS004G034082P06AtanP6 = N3.frac (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c8a2cd515c4e242
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10460411091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10460411091 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10460411091 : Int) * (970748293735948039301488733981583974401113953077149486150341849224496039858020603028420588337477322808056646920510793413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (10154426218364836695708996645752509595573272477523068063591986773069368124216416781224998910458093038462383013603582098802554943583 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanH0) = N3.frac (10154426218364836695708996645752509595573272477523068063591986773069368124216416781224998910458093038462383013603582098802554943583) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10460411091 : Int) * (1716267703655262163754474350743566563756946084663747948987595614068607555577278915631598268805604781482162434793202277681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17952865722440605578249961699393027780419917452305694051218347382826218109286967276673223801070547579178643351574377396860794159971 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) = N3.frac (17952865722440605578249961699393027780419917452305694051218347382826218109286967276673223801070547579178643351574377396860794159971) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17952865722440605578249961699393027780419917452305694051218347382826218109286967276673223801070547579178643351574377396860794159971 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1380989670956969659865381669184079060032301342485053388555257490986632162252843636667171061620811352244511027044182876681599550767 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) / (13 : Rat)) = N3.frac (1380989670956969659865381669184079060032301342485053388555257490986632162252843636667171061620811352244511027044182876681599550767) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((10154426218364836695708996645752509595573272477523068063591986773069368124216416781224998910458093038462383013603582098802554943583 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (1380989670956969659865381669184079060032301342485053388555257490986632162252843636667171061620811352244511027044182876681599550767 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanH0) - ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) / (13 : Rat))) = N3.frac (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((10154426218364836695708996645752509595573272477523068063591986773069368124216416781224998910458093038462383013603582098802554943583 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (1380989670956969659865381669184079060032301342485053388555257490986632162252843636667171061620811352244511027044182876681599550767 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3068987009688247412342928644459099034646650472158869091855906147624033100456221628342998698150059824071476211321058422715771604321987259343779648397462447 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanH0) + ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) / (13 : Rat))) = N3.frac (3068987009688247412342928644459099034646650472158869091855906147624033100456221628342998698150059824071476211321058422715771604321987259343779648397462447) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20920822183 : Int) * 549755813888 - (10460411091 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G034082P06AtanUp - q11EdgeS004G034082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((3068987009688247412342928644459099034646650472158869091855906147624033100456221628342998698150059824071476211321058422715771604321987259343779648397462447 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanH0) + ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P06AtanUp - q11EdgeS004G034082P06AtanDown)) = N3.frac (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082P06AtanSeries.lo = N3.frac (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_283fb04fcb3d136f
  have hBridge52 : q11EdgeS004G034082P06AtanSeries.hi = N3.frac (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f54ee8f67044b4a
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanH0) - ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) / (13 : Rat))) = q11EdgeS004G034082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanH0) + ((q11EdgeS004G034082P06AtanDown * q11EdgeS004G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P06AtanUp - q11EdgeS004G034082P06AtanDown)) = q11EdgeS004G034082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c85681f564d149a : q11EdgeS004G034082P06AtanShifted.lo = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8470c1f07aa0c05 : q11EdgeS004G034082P06AtanShifted.hi = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanShifted_exact : atanS q11EdgeS004G034082P06AtanReduced = q11EdgeS004G034082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P06AtanReduced q11EdgeS004G034082P06AtanRatio q11EdgeS004G034082P06AtanIndex q11EdgeS004G034082P06AtanSeries q11EdgeS004G034082P06AtanShifted
    q11EdgeS004G034082P06AtanIndex_exact q11EdgeS004G034082P06AtanRatio_exact q11EdgeS004G034082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P06AtanSeries.lo = N3.frac (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_283fb04fcb3d136f
  have hBridge9 : q11EdgeS004G034082P06AtanSeries.hi = N3.frac (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f54ee8f67044b4a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (3068987009688247412341865282412462168008554128273597350979681275590319609347034080074938991385125134471242489603610397974543330831163238528734816743371857 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P06AtanSeries.lo) = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (3068987009834960448460074275450543728673795128862141831715038702931744944872208947611261608763624014706174015141436031173015445852107800192964949891959727 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P06AtanSeries.hi) = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P06AtanShifted.lo = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c85681f564d149a
  have hBridge21 : q11EdgeS004G034082P06AtanShifted.hi = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8470c1f07aa0c05
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P06AtanSeries.lo) = q11EdgeS004G034082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P06AtanSeries.hi) = q11EdgeS004G034082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed75497efb84a1ea : q11EdgeS004G034082P06AtanPositive.lo = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fc7eac0f963d66d : q11EdgeS004G034082P06AtanPositive.hi = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P06AtanPositive_exact : atanP q11EdgeS004G034082P06AtanMagnitude = q11EdgeS004G034082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P06AtanMagnitude q11EdgeS004G034082P06AtanReduced q11EdgeS004G034082P06AtanShifted q11EdgeS004G034082P06AtanPositive
    q11EdgeS004G034082P06AtanReduced_exact q11EdgeS004G034082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P06AtanMagnitude = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hInt5 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (68440608651815181763 : Int) * 1 ≤ (1 : Int) * 87726297830000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19285689178184818237 rfl
  have hBridge8 : q11EdgeS004G034082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P06AtanShifted.lo = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c85681f564d149a
  have hBridge10 : q11EdgeS004G034082P06AtanShifted.hi = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8470c1f07aa0c05
  have hBridge11 : q11EdgeS004G034082P06AtanPositive.lo = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed75497efb84a1ea
  have hBridge12 : q11EdgeS004G034082P06AtanPositive.hi = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fc7eac0f963d66d
  have hInt13 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G034082P06AtanShifted.lo = q11EdgeS004G034082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt19 : (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G034082P06AtanShifted.hi = q11EdgeS004G034082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G034082P06AtanValue_exact : atanI q11EdgeS004G034082P06AtanArgument = q11EdgeS004G034082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P06AtanArgument q11EdgeS004G034082P06AtanMagnitude q11EdgeS004G034082P06AtanPositive q11EdgeS004G034082P06AtanValue
    q11EdgeS004G034082P06AtanMagnitude_exact q11EdgeS004G034082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P06AtanArgument = N3.frac (68440608651815181763) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (0 : Int) * 87726297830000000000 ≤ (68440608651815181763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68440608651815181763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P06AtanPositive.lo = N3.frac (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed75497efb84a1ea
  have hBridge10 : q11EdgeS004G034082P06AtanPositive.hi = N3.frac (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fc7eac0f963d66d
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (728455249602 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14683617159295257365451390343887781437705730192054271300794349758751443473040985773831985239102295715792737019949272319340620998446408584870102630280064015082235107475456 rfl
  have hInt13 : (10192287573311099569437432402127478085743413380152938756606660854971092974817010886434506937049424932550317970834267186345994967071772457155041424027881271898637409335681 : Int) * 1099511627776 < ((728455249602 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 700359696661952350797120804532942117023361454998706530639575738282388455862819202120883236794592718082890096617019518288146625701124085119295357047935984917764892524543 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P06AtanPositive.lo) = N3.frac (728455249602) 1099511627776 := root129_rdn_cert (728455249602 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((728455249604 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14683617176321620392154642588794036195226553175508997022109770052830145697747061685798625459757750168742039042519148241000658677665522102953373890618246420791542608297983 rfl
  have hInt17 : (10192287573325091214895608221733801655233797576324528471320386283301555198666394380445060305700368807128753780512120407291626739190793941717301513859345000056602881541759 : Int) * 1099511627776 ≤ (728455249604 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 700359679635589324093868559626687359502538471543980809324155444203686231156743290154243016139138265133588074047143596628108946482010567036024096709753579208457391702016 rfl
  have hBridge18 : (rup q11EdgeS004G034082P06AtanPositive.hi) = N3.frac (728455249604) 1099511627776 := root129_rup_cert (728455249604 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P06AtanValue.lo = N3.frac (364227624801) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G034082P06AtanValue.hi = N3.frac (182113812401) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (728455249602 : Int) * 549755813888 = (364227624801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P06AtanPositive.lo) = q11EdgeS004G034082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (728455249604 : Int) * 274877906944 = (182113812401 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P06AtanPositive.hi) = q11EdgeS004G034082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P06 : EV := ⟨⟨((64581698309 : Rat) / 1099511627776), ((32290849157 : Rat) / 549755813888)⟩, ⟨((498933274649 : Rat) / 2199023255552), ((498933274655 : Rat) / 2199023255552)⟩, ⟨((364227624801 : Rat) / 549755813888), ((182113812401 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G034082P06AtU_exact : edge q11EdgeS004G034082P06U q11EdgeS004G034082Y = q11EdgeS004G034082P06 := by
  refine q11Edge082_exact q11EdgeS004G034082P06U q11EdgeS004G034082Y q11EdgeS004G034082P06LogArgument q11EdgeS004G034082P06AtanArgument q11EdgeS004G034082P06LogValue q11EdgeS004G034082P06AtanValue q11EdgeS004G034082P06
    q11EdgeS004G034082P06LogArgument_exact q11EdgeS004G034082P06AtanArgument_exact q11EdgeS004G034082P06LogValue_exact q11EdgeS004G034082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P06U = N3.frac (205321825955445545289) (266039101064644805000) := rfl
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
  have hInt17 : 0 < (266039101064644805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266039101064644804999 rfl
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (205321825955445545289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205321825955445545289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P06LogValue.lo = N3.frac (498933274649) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082P06LogValue.hi = N3.frac (498933274655) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (498933274649 : Int) * (2199023255552 : Int) = (498933274649 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) = N3.frac (498933274649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (498933274655 : Int) * (2199023255552 : Int) = (498933274655 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) = N3.frac (498933274655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P06AtanValue.lo = N3.frac (364227624801) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G034082P06AtanValue.hi = N3.frac (182113812401) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((498933274649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1700089980903 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1700089980903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (205321825955445545289 : Int) * (-1700089980903 : Int) * (585026170127302768297624207360000 : Int) = (-349065579167562506819232431615967 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) - (1 : Rat))) = N3.frac (-349065579167562506819232431615967) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (364227624801 : Int) * (228525847705977643866259456 : Int) = (149776598865028221008578125 : Int) * 53207820212928961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.lo) = N3.frac (149776598865028221008578125) (228525847705977643866259456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-349065579167562506819232431615967 : Int) * 228525847705977643866259456 + (149776598865028221008578125 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (34362513926909738962727568384033 : Int) * 585026170127302768297624207360000 * 228525847705977643866259456 := rfl
  have hBridge57 : ((q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.lo)) = N3.frac (34362513926909738962727568384033) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((498933274655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1700089980897 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1700089980897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (205321825955445545289 : Int) * (-1700089980897 : Int) * (585026170127302768297624207360000 : Int) = (-349065579166330575863499758344233 : Int) * 266039101064644805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) - (1 : Rat))) = N3.frac (-349065579166330575863499758344233) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (182113812401 : Int) * (114262923852988821933129728 : Int) = (74888299432719719014828125 : Int) * 53207820212928961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.hi) = N3.frac (74888299432719719014828125) (114262923852988821933129728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (585026170127302768297624207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-349065579166330575863499758344233 : Int) * 114262923852988821933129728 + (74888299432719719014828125 : Int) * 585026170127302768297624207360000) * (585026170127302768297624207360000 : Int) = (34362513929194385492420241655767 : Int) * 585026170127302768297624207360000 * 114262923852988821933129728 := rfl
  have hBridge77 : ((q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.hi)) = N3.frac (34362513929194385492420241655767) (585026170127302768297624207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (64581698309 : Int) * 585026170127302768297624207360000 ≤ (34362513926909738962727568384033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220821470238142425579700363460608 rfl
  have hInt80 : (34362513926909738962727568384033 : Int) * 1099511627776 < ((64581698309 : Int)+1) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364204699889160342717923843899391 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.lo))) = N3.frac (64581698309) 1099511627776 := root129_rdn_cert (64581698309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (585026170127302768297624207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((64581698314 : Int)-1) * 585026170127302768297624207360000 < (34362513929194385492420241655767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392712214484112058414381444104191 rfl
  have hInt84 : (34362513929194385492420241655767 : Int) * 1099511627776 ≤ (64581698314 : Int) * 585026170127302768297624207360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192313955643190709883242763255808 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.hi))) = N3.frac (64581698314) 1099511627776 := root129_rup_cert (64581698314 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P06.g.lo = N3.frac (64581698309) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (64581698309 : Int) * 1099511627776 = (64581698309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.lo))) = q11EdgeS004G034082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P06.g.hi = N3.frac (32290849157) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (64581698314 : Int) * 549755813888 = (32290849157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P06AtanValue.hi))) = q11EdgeS004G034082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P06.l.lo = N3.frac (498933274649) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (498933274649 : Int) * 2199023255552 = (498933274649 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.lo) = q11EdgeS004G034082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P06.l.hi = N3.frac (498933274655) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (498933274655 : Int) * 2199023255552 = (498933274655 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P06LogValue.hi) = q11EdgeS004G034082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P06.a.lo = N3.frac (364227624801) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (364227624801 : Int) * 549755813888 = (364227624801 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G034082P06AtanValue.lo = q11EdgeS004G034082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P06.a.hi = N3.frac (182113812401) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (182113812401 : Int) * 274877906944 = (182113812401 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G034082P06AtanValue.hi = q11EdgeS004G034082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P06_exact : edge (q11EdgeS004G034082X - pinnedEdge 6) q11EdgeS004G034082Y = q11EdgeS004G034082P06 := by
  rw [q11EdgeS004G034082P06U_exact]
  exact q11EdgeS004G034082P06AtU_exact

end Li2Lean.P0.Q11Data
end
