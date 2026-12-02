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
def q11EdgeS004G034082F00U : Rat := ((604380477552412752789 : Rat) / 266039101064644805000)
def q11EdgeS004G034082F00LogArgument : Rat := ((434538891625103259748257650149920827278521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082F00AtanArgument : Rat := ((201460159184137584263 : Rat) / 87726297830000000000)
theorem q11EdgeS004G034082F00U_exact : q11EdgeS004G034082X + frequencyEdge 0 = q11EdgeS004G034082F00U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 2 + (1 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (604380477552412752789 : Int) * 266039101064644805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G034082X + frequencyEdge 0) = N3.frac (604380477552412752789) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082F00U = N3.frac (604380477552412752789) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (604380477552412752789 : Int) * 266039101064644805000 = (604380477552412752789 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X + frequencyEdge 0) = q11EdgeS004G034082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082F00LogArgument_exact : q11EdgeS004G034082F00U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082F00LogArgument := by
  have hBridge1 : q11EdgeS004G034082F00U = N3.frac (604380477552412752789) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604380477552412752789 : Int) * (604380477552412752789 : Int) * (70776803295284292617219560813488025000000 : Int) = (365275761646482495368157650149920827278521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082F00U * q11EdgeS004G034082F00U) = N3.frac (365275761646482495368157650149920827278521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00U ^ 2) = (q11EdgeS004G034082F00U * q11EdgeS004G034082F00U) := pow_two q11EdgeS004G034082F00U
  have hBridge8 : (q11EdgeS004G034082F00U ^ 2) = N3.frac (365275761646482495368157650149920827278521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((365275761646482495368157650149920827278521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (434538891625103259748257650149920827278521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082F00U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (434538891625103259748257650149920827278521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082F00LogArgument = N3.frac (434538891625103259748257650149920827278521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (434538891625103259748257650149920827278521 : Int) * 70776803295284292617219560813488025000000 = (434538891625103259748257650149920827278521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082F00U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082F00AtanArgument_exact : q11EdgeS004G034082F00U / q11EdgeS004G034082Y = q11EdgeS004G034082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G034082F00U = N3.frac (604380477552412752789) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (604380477552412752789 : Int) * 53207820212928961 * (87726297830000000000 : Int) = (201460159184137584263 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082F00U / q11EdgeS004G034082Y) = N3.frac (201460159184137584263) (87726297830000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082F00AtanArgument = N3.frac (201460159184137584263) (87726297830000000000) := rfl
  have hInt10 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201460159184137584263 : Int) * 87726297830000000000 = (201460159184137584263 : Int) * 87726297830000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082F00U / q11EdgeS004G034082Y) = q11EdgeS004G034082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082F00LogK : Int := 3
def q11EdgeS004G034082F00LogDown : Rat := ((421907798369 : Rat) / 549755813888)
def q11EdgeS004G034082F00LogUp : Rat := ((843815596739 : Rat) / 1099511627776)
def q11EdgeS004G034082F00LogY : Rat := ((-127848015519 : Rat) / 971663612257)
theorem q11EdgeS004G034082F00LogK_exact : logRed q11EdgeS004G034082F00LogArgument = q11EdgeS004G034082F00LogK := by
  have hBridge1 : q11EdgeS004G034082F00LogArgument = N3.frac (434538891625103259748257650149920827278521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30837875528003343102205364578309225136119 : Int) * 434538891625103259748257650149920827278521 + (189331188017985818714105978064595258321942 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082F00LogArgument.num = (434538891625103259748257650149920827278521 : Int) ∧ q11EdgeS004G034082F00LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (-30837875528003343102205364578309225136119) (189331188017985818714105978064595258321942) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 434538891625103259748257650149920827278521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (434538891625103259748257650149920827278521 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 434538891625103259748257650149920827278521 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (566214426362274340937756486507904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434538891625103259748257650149920827278521 : Int) * 1 * (566214426362274340937756486507904200000000 : Int) = (434538891625103259748257650149920827278521 : Int) * 70776803295284292617219560813488025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082F00LogArgument / pow2z (3 : Int)) = N3.frac (434538891625103259748257650149920827278521) (566214426362274340937756486507904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (566214426362274340937756486507904200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566214426362274340937756486507904199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (434538891625103259748257650149920827278521 : Int) * 3 ≤ (4 : Int) * 566214426362274340937756486507904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961241030573787584506252995581854318164437 rfl
  have hBridge42 : (q11EdgeS004G034082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (566214426362274340937756486507904200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566214426362274340937756486507904199999999 rfl
  have hInt45 : (2 : Int) * 566214426362274340937756486507904200000000 ≤ (434538891625103259748257650149920827278521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171187822150761097369259977433954081835563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G034082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 434538891625103259748257650149920827278521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G034082F00LogDown_exact : rdn (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK) = q11EdgeS004G034082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogArgument = N3.frac (434538891625103259748257650149920827278521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (566214426362274340937756486507904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434538891625103259748257650149920827278521 : Int) * 1 * (566214426362274340937756486507904200000000 : Int) = (434538891625103259748257650149920827278521 : Int) * 70776803295284292617219560813488025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK) = N3.frac (434538891625103259748257650149920827278521) (566214426362274340937756486507904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (566214426362274340937756486507904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (843815596738 : Int) * 566214426362274340937756486507904200000000 ≤ (434538891625103259748257650149920827278521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149257500631856718586750961794669231799296 rfl
  have hInt18 : (434538891625103259748257650149920827278521 : Int) * 1099511627776 < ((843815596738 : Int)+1) * 566214426362274340937756486507904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416956925730417622351005524713234968200703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK)) = N3.frac (843815596738) 1099511627776 := root129_rdn_cert (843815596738 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F00LogDown = N3.frac (421907798369) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (843815596738 : Int) * 549755813888 = (421907798369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK)) = q11EdgeS004G034082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F00LogUp_exact : rup (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK) = q11EdgeS004G034082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G034082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogArgument = N3.frac (434538891625103259748257650149920827278521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (566214426362274340937756486507904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434538891625103259748257650149920827278521 : Int) * 1 * (566214426362274340937756486507904200000000 : Int) = (434538891625103259748257650149920827278521 : Int) * 70776803295284292617219560813488025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK) = N3.frac (434538891625103259748257650149920827278521) (566214426362274340937756486507904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (566214426362274340937756486507904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((843815596739 : Int)-1) * 566214426362274340937756486507904200000000 < (434538891625103259748257650149920827278521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149257500631856718586750961794669231799295 rfl
  have hInt18 : (434538891625103259748257650149920827278521 : Int) * 1099511627776 ≤ (843815596739 : Int) * 566214426362274340937756486507904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416956925730417622351005524713234968200704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK)) = N3.frac (843815596739) 1099511627776 := root129_rup_cert (843815596739 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F00LogUp = N3.frac (843815596739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (843815596739 : Int) * 1099511627776 = (843815596739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082F00LogArgument / pow2z q11EdgeS004G034082F00LogK)) = q11EdgeS004G034082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F00LogY_exact : logCoordinate q11EdgeS004G034082F00LogDown = q11EdgeS004G034082F00LogY := by
  have hBridge1 : q11EdgeS004G034082F00LogDown = N3.frac (421907798369) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((421907798369 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127848015519 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082F00LogDown - (1 : Rat)) = N3.frac (-127848015519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((421907798369 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (971663612257 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082F00LogDown + (1 : Rat)) = N3.frac (971663612257) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-127848015519 : Int) * 549755813888 * (971663612257 : Int) = (-127848015519 : Int) * 549755813888 * (971663612257 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082F00LogDown - (1 : Rat)) / (q11EdgeS004G034082F00LogDown + (1 : Rat))) = N3.frac (-127848015519) (971663612257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082F00LogDown = ((q11EdgeS004G034082F00LogDown - (1 : Rat)) / (q11EdgeS004G034082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082F00LogDown = N3.frac (-127848015519) (971663612257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt23 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-127848015519 : Int) * 971663612257 = (-127848015519 : Int) * 971663612257 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082F00LogDown = q11EdgeS004G034082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082F00LogH0 : Rat := ((41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724 : Rat) / 41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695)
def q11EdgeS004G034082F00LogH1 : Rat := ((44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967 : Rat) / 131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165)
def q11EdgeS004G034082F00LogH2 : Rat := ((9373424674028980758266839754612497867269298708581051594017475373214255264 : Rat) / 46286924414834430123461402348676407326686154105201862649561357496035080695)
def q11EdgeS004G034082F00LogH3 : Rat := ((9939098426035045447859946883855491114362290830775 : Rat) / 68636397681484705441902356678993376965090836348877)
def q11EdgeS004G034082F00LogH4 : Rat := ((10532537964876856230528788 : Rat) / 93468887363047842422770851)
def q11EdgeS004G034082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F00LogP1 : Rat := ((16345115072146464839361 : Rat) / 944130175384321640634049)
def q11EdgeS004G034082F00LogP2 : Rat := ((267162786721709534490736531847153043534888321 : Rat) / 891381788071229940803926710116797103442738134401)
def q11EdgeS004G034082F00LogP3 : Rat := ((4366806491961665936451073821856397027252342784540393769534340002881 : Rat) / 841580443906080547699298224521389224121566438276397502719297409018819649)
def q11EdgeS004G034082F00LogP4 : Rat := ((71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041 : Rat) / 794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801)
def q11EdgeS004G034082F00LogP5 : Rat := ((1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801 : Rat) / 750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249)
def q11EdgeS004G034082F00LogP6 : Rat := ((19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161 : Rat) / 708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201)
theorem q11EdgeS004G034082F00LogH6_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 6 0 = q11EdgeS004G034082F00LogH6 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082F00LogH5_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 5 1 = q11EdgeS004G034082F00LogH5 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16345115072146464839361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 944130175384321640634049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH6)) = q11EdgeS004G034082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 5 0 q11EdgeS004G034082F00LogH6 q11EdgeS004G034082F00LogH5 q11EdgeS004G034082F00LogH6_exact hBridge32
theorem q11EdgeS004G034082F00LogH4_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 4 2 = q11EdgeS004G034082F00LogH4 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH4 = N3.frac (10532537964876856230528788) (93468887363047842422770851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10385431929227538046974539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16345115072146464839361 : Int) * (1 : Int) * (10385431929227538046974539 : Int) = (16345115072146464839361 : Int) * 944130175384321640634049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH5) = N3.frac (16345115072146464839361) (10385431929227538046974539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10385431929227538046974539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93468887363047842422770851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10385431929227538046974539 + (16345115072146464839361 : Int) * 9) * (93468887363047842422770851 : Int) = (10532537964876856230528788 : Int) * 9 * 10385431929227538046974539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH5)) = N3.frac (10532537964876856230528788) (93468887363047842422770851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93468887363047842422770851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93468887363047842422770851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10532537964876856230528788 : Int) * 93468887363047842422770851 = (10532537964876856230528788 : Int) * 93468887363047842422770851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH5)) = q11EdgeS004G034082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 4 1 q11EdgeS004G034082F00LogH5 q11EdgeS004G034082F00LogH4 q11EdgeS004G034082F00LogH5_exact hBridge32
theorem q11EdgeS004G034082F00LogH3_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 3 3 = q11EdgeS004G034082F00LogH3 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH3 = N3.frac (9939098426035045447859946883855491114362290830775) (68636397681484705441902356678993376965090836348877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F00LogH4 = N3.frac (10532537964876856230528788) (93468887363047842422770851) := rfl
  have hInt19 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93468887363047842422770851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9805199668783529348843193811284768137870119478411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16345115072146464839361 : Int) * (10532537964876856230528788 : Int) * (9805199668783529348843193811284768137870119478411 : Int) = (19128393893073728430964724652960425213167336052 : Int) * 944130175384321640634049 * 93468887363047842422770851 := rfl
  have hBridge23 : ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH4) = N3.frac (19128393893073728430964724652960425213167336052) (9805199668783529348843193811284768137870119478411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9805199668783529348843193811284768137870119478411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68636397681484705441902356678993376965090836348877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9805199668783529348843193811284768137870119478411 + (19128393893073728430964724652960425213167336052 : Int) * 7) * (68636397681484705441902356678993376965090836348877 : Int) = (9939098426035045447859946883855491114362290830775 : Int) * 7 * 9805199668783529348843193811284768137870119478411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH4)) = N3.frac (9939098426035045447859946883855491114362290830775) (68636397681484705441902356678993376965090836348877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68636397681484705441902356678993376965090836348877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68636397681484705441902356678993376965090836348877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9939098426035045447859946883855491114362290830775 : Int) * 68636397681484705441902356678993376965090836348877 = (9939098426035045447859946883855491114362290830775 : Int) * 68636397681484705441902356678993376965090836348877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH4)) = q11EdgeS004G034082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 3 2 q11EdgeS004G034082F00LogH4 q11EdgeS004G034082F00LogH3 q11EdgeS004G034082F00LogH4_exact hBridge32
theorem q11EdgeS004G034082F00LogH2_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 2 4 = q11EdgeS004G034082F00LogH2 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH2 = N3.frac (9373424674028980758266839754612497867269298708581051594017475373214255264) (46286924414834430123461402348676407326686154105201862649561357496035080695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F00LogH3 = N3.frac (9939098426035045447859946883855491114362290830775) (68636397681484705441902356678993376965090836348877) := rfl
  have hInt19 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68636397681484705441902356678993376965090836348877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9257384882966886024692280469735281465337230821040372529912271499207016139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16345115072146464839361 : Int) * (9939098426035045447859946883855491114362290830775 : Int) * (9257384882966886024692280469735281465337230821040372529912271499207016139 : Int) = (23207958212418946714911856975443280386413577508135812821040774801447825 : Int) * 944130175384321640634049 * 68636397681484705441902356678993376965090836348877 := rfl
  have hBridge23 : ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH3) = N3.frac (23207958212418946714911856975443280386413577508135812821040774801447825) (9257384882966886024692280469735281465337230821040372529912271499207016139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9257384882966886024692280469735281465337230821040372529912271499207016139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46286924414834430123461402348676407326686154105201862649561357496035080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9257384882966886024692280469735281465337230821040372529912271499207016139 + (23207958212418946714911856975443280386413577508135812821040774801447825 : Int) * 5) * (46286924414834430123461402348676407326686154105201862649561357496035080695 : Int) = (9373424674028980758266839754612497867269298708581051594017475373214255264 : Int) * 5 * 9257384882966886024692280469735281465337230821040372529912271499207016139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH3)) = N3.frac (9373424674028980758266839754612497867269298708581051594017475373214255264) (46286924414834430123461402348676407326686154105201862649561357496035080695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46286924414834430123461402348676407326686154105201862649561357496035080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46286924414834430123461402348676407326686154105201862649561357496035080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9373424674028980758266839754612497867269298708581051594017475373214255264 : Int) * 46286924414834430123461402348676407326686154105201862649561357496035080695 = (9373424674028980758266839754612497867269298708581051594017475373214255264 : Int) * 46286924414834430123461402348676407326686154105201862649561357496035080695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH3)) = q11EdgeS004G034082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 2 3 q11EdgeS004G034082F00LogH3 q11EdgeS004G034082F00LogH2 q11EdgeS004G034082F00LogH3_exact hBridge32
theorem q11EdgeS004G034082F00LogH1_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 1 5 = q11EdgeS004G034082F00LogH1 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH1 = N3.frac (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967) (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F00LogH2 = N3.frac (9373424674028980758266839754612497867269298708581051594017475373214255264) (46286924414834430123461402348676407326686154105201862649561357496035080695) := rfl
  have hInt19 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46286924414834430123461402348676407326686154105201862649561357496035080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43700882065778469839502272057016711680409228236297168893738269834752464547303696494238286679584055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16345115072146464839361 : Int) * (9373424674028980758266839754612497867269298708581051594017475373214255264 : Int) * (43700882065778469839502272057016711680409228236297168893738269834752464547303696494238286679584055 : Int) = (153209704917100657495889399526343633067303717963430835078064110228079371320026338427477008646304 : Int) * 944130175384321640634049 * 46286924414834430123461402348676407326686154105201862649561357496035080695 := rfl
  have hBridge23 : ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH2) = N3.frac (153209704917100657495889399526343633067303717963430835078064110228079371320026338427477008646304) (43700882065778469839502272057016711680409228236297168893738269834752464547303696494238286679584055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43700882065778469839502272057016711680409228236297168893738269834752464547303696494238286679584055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43700882065778469839502272057016711680409228236297168893738269834752464547303696494238286679584055 + (153209704917100657495889399526343633067303717963430835078064110228079371320026338427477008646304 : Int) * 3) * (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 : Int) = (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967 : Int) * 3 * 43700882065778469839502272057016711680409228236297168893738269834752464547303696494238286679584055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH2)) = N3.frac (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967) (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967 : Int) * 131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 = (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967 : Int) * 131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH2)) = q11EdgeS004G034082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 1 4 q11EdgeS004G034082F00LogH2 q11EdgeS004G034082F00LogH1 q11EdgeS004G034082F00LogH2_exact hBridge32
theorem q11EdgeS004G034082F00LogH0_exact : hsum (q11EdgeS004G034082F00LogY ^ 2) 0 6 = q11EdgeS004G034082F00LogH0 := by
  have hBridge1 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt2 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge6 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge8 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F00LogH0 = N3.frac (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724) (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F00LogH1 = N3.frac (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967) (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165) := rfl
  have hInt19 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16345115072146464839361 : Int) * (44160511180529771811989940255595742579611139390187461398972462165436702661263775509520717705522967 : Int) * (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) = (240602878963523216121677820094479532290106004021308072500797660895568698710709461503329027514017007799566491288050368029 : Int) * 944130175384321640634049 * 131102646197335409518506816171050135041227684708891506681214809504257393641911089482714860038752165 := rfl
  have hBridge23 : ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH1) = N3.frac (240602878963523216121677820094479532290106004021308072500797660895568698710709461503329027514017007799566491288050368029) (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 + (240602878963523216121677820094479532290106004021308072500797660895568698710709461503329027514017007799566491288050368029 : Int) * 1) * (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) = (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724 : Int) * 1 * 41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH1)) = N3.frac (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724) (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724 : Int) * 41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 = (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724 : Int) * 41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F00LogY ^ 2) * q11EdgeS004G034082F00LogH1)) = q11EdgeS004G034082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 0 5 q11EdgeS004G034082F00LogH1 q11EdgeS004G034082F00LogH0 q11EdgeS004G034082F00LogH1_exact hBridge32
theorem q11EdgeS004G034082F00LogP0_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F00LogP0 := by
  have hBridge1 : q11EdgeS004G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082F00LogP1_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F00LogP1 := by
  have hBridge1 : q11EdgeS004G034082F00LogP1 = N3.frac (16345115072146464839361) (944130175384321640634049) := rfl
  have hBridge2 : q11EdgeS004G034082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt4 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge8 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge10 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16345115072146464839361 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 1 * 944130175384321640634049 := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogP0 * (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16345115072146464839361 : Int) * 944130175384321640634049 = (16345115072146464839361 : Int) * 944130175384321640634049 := rfl
  have hBridge19 : (q11EdgeS004G034082F00LogP0 * (q11EdgeS004G034082F00LogY ^ 2)) = q11EdgeS004G034082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 0 q11EdgeS004G034082F00LogP0 q11EdgeS004G034082F00LogP1 q11EdgeS004G034082F00LogP0_exact hBridge19
theorem q11EdgeS004G034082F00LogP2_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F00LogP2 := by
  have hBridge1 : q11EdgeS004G034082F00LogP2 = N3.frac (267162786721709534490736531847153043534888321) (891381788071229940803926710116797103442738134401) := rfl
  have hBridge2 : q11EdgeS004G034082F00LogP1 = N3.frac (16345115072146464839361) (944130175384321640634049) := rfl
  have hBridge3 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt4 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge8 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge10 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge9.trans hBridge8
  have hInt11 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891381788071229940803926710116797103442738134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16345115072146464839361 : Int) * (16345115072146464839361 : Int) * (891381788071229940803926710116797103442738134401 : Int) = (267162786721709534490736531847153043534888321 : Int) * 944130175384321640634049 * 944130175384321640634049 := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogP1 * (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (267162786721709534490736531847153043534888321) (891381788071229940803926710116797103442738134401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (891381788071229940803926710116797103442738134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (891381788071229940803926710116797103442738134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267162786721709534490736531847153043534888321 : Int) * 891381788071229940803926710116797103442738134401 = (267162786721709534490736531847153043534888321 : Int) * 891381788071229940803926710116797103442738134401 := rfl
  have hBridge19 : (q11EdgeS004G034082F00LogP1 * (q11EdgeS004G034082F00LogY ^ 2)) = q11EdgeS004G034082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 1 q11EdgeS004G034082F00LogP1 q11EdgeS004G034082F00LogP2 q11EdgeS004G034082F00LogP1_exact hBridge19
theorem q11EdgeS004G034082F00LogP3_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F00LogP3 := by
  have hBridge1 : q11EdgeS004G034082F00LogP3 = N3.frac (4366806491961665936451073821856397027252342784540393769534340002881) (841580443906080547699298224521389224121566438276397502719297409018819649) := rfl
  have hBridge2 : q11EdgeS004G034082F00LogP2 = N3.frac (267162786721709534490736531847153043534888321) (891381788071229940803926710116797103442738134401) := rfl
  have hBridge3 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt4 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge8 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge10 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge9.trans hBridge8
  have hInt11 : (891381788071229940803926710116797103442738134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841580443906080547699298224521389224121566438276397502719297409018819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267162786721709534490736531847153043534888321 : Int) * (16345115072146464839361 : Int) * (841580443906080547699298224521389224121566438276397502719297409018819649 : Int) = (4366806491961665936451073821856397027252342784540393769534340002881 : Int) * 891381788071229940803926710116797103442738134401 * 944130175384321640634049 := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogP2 * (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (4366806491961665936451073821856397027252342784540393769534340002881) (841580443906080547699298224521389224121566438276397502719297409018819649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841580443906080547699298224521389224121566438276397502719297409018819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841580443906080547699298224521389224121566438276397502719297409018819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4366806491961665936451073821856397027252342784540393769534340002881 : Int) * 841580443906080547699298224521389224121566438276397502719297409018819649 = (4366806491961665936451073821856397027252342784540393769534340002881 : Int) * 841580443906080547699298224521389224121566438276397502719297409018819649 := rfl
  have hBridge19 : (q11EdgeS004G034082F00LogP2 * (q11EdgeS004G034082F00LogY ^ 2)) = q11EdgeS004G034082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 2 q11EdgeS004G034082F00LogP2 q11EdgeS004G034082F00LogP3 q11EdgeS004G034082F00LogP2_exact hBridge19
theorem q11EdgeS004G034082F00LogP4_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F00LogP4 := by
  have hBridge1 : q11EdgeS004G034082F00LogP4 = N3.frac (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041) (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801) := rfl
  have hBridge2 : q11EdgeS004G034082F00LogP3 = N3.frac (4366806491961665936451073821856397027252342784540393769534340002881) (841580443906080547699298224521389224121566438276397502719297409018819649) := rfl
  have hBridge3 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt4 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge8 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge10 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge9.trans hBridge8
  have hInt11 : (841580443906080547699298224521389224121566438276397502719297409018819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4366806491961665936451073821856397027252342784540393769534340002881 : Int) * (16345115072146464839361 : Int) * (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 : Int) = (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041 : Int) * 841580443906080547699298224521389224121566438276397502719297409018819649 * 944130175384321640634049 := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogP3 * (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041) (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041 : Int) * 794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 = (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041 : Int) * 794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 := rfl
  have hBridge19 : (q11EdgeS004G034082F00LogP3 * (q11EdgeS004G034082F00LogY ^ 2)) = q11EdgeS004G034082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 3 q11EdgeS004G034082F00LogP3 q11EdgeS004G034082F00LogP4 q11EdgeS004G034082F00LogP3_exact hBridge19
theorem q11EdgeS004G034082F00LogP5_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F00LogP5 := by
  have hBridge1 : q11EdgeS004G034082F00LogP5 = N3.frac (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801) (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249) := rfl
  have hBridge2 : q11EdgeS004G034082F00LogP4 = N3.frac (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041) (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801) := rfl
  have hBridge3 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt4 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge8 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge10 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge9.trans hBridge8
  have hInt11 : (794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71375954608909656355481178255361890231512412316308391120379251410333288886727121942199041 : Int) * (16345115072146464839361 : Int) * (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 : Int) = (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801 : Int) * 794561492105063087990950401036667485098349604296312161704332178813681173587339936258877939628801 * 944130175384321640634049 := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogP4 * (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801) (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801 : Int) * 750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 = (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801 : Int) * 750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 := rfl
  have hBridge19 : (q11EdgeS004G034082F00LogP4 * (q11EdgeS004G034082F00LogY ^ 2)) = q11EdgeS004G034082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 4 q11EdgeS004G034082F00LogP4 q11EdgeS004G034082F00LogP5 q11EdgeS004G034082F00LogP4_exact hBridge19
theorem q11EdgeS004G034082F00LogP6_exact : (q11EdgeS004G034082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F00LogP6 := by
  have hBridge1 : q11EdgeS004G034082F00LogP6 = N3.frac (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161) (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201) := rfl
  have hBridge2 : q11EdgeS004G034082F00LogP5 = N3.frac (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801) (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249) := rfl
  have hBridge3 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hInt4 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge8 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge10 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge9.trans hBridge8
  have hInt11 : (750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1166648191466931157308347976911501560322533685396050495671767575009098602596985479460884752313351992867153252801 : Int) * (16345115072146464839361 : Int) * (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 : Int) = (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161 : Int) * 750169480894781507881392218334938563285358562950029216560172642434118666696137948519430176417766056733142090297341645249 * 944130175384321640634049 := rfl
  have hBridge15 : (q11EdgeS004G034082F00LogP5 * (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161) (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161 : Int) * 708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 = (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161 : Int) * 708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 := rfl
  have hBridge19 : (q11EdgeS004G034082F00LogP5 * (q11EdgeS004G034082F00LogY ^ 2)) = q11EdgeS004G034082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00LogY ^ 2) 5 q11EdgeS004G034082F00LogP5 q11EdgeS004G034082F00LogP6 q11EdgeS004G034082F00LogP5_exact hBridge19
def q11EdgeS004G034082F00LogPositive : QI := ⟨((249417909765 : Rat) / 137438953472), ((997671639069 : Rat) / 549755813888)⟩
theorem q11EdgeS004G034082F00LogPositive_exact : logPos q11EdgeS004G034082F00LogArgument q11EdgeS004G034082F00LogK = q11EdgeS004G034082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082F00LogArgument q11EdgeS004G034082F00LogK q11EdgeS004G034082F00LogDown q11EdgeS004G034082F00LogUp q11EdgeS004G034082F00LogY q11EdgeS004G034082F00LogH0 q11EdgeS004G034082F00LogP6 q11EdgeS004G034082F00LogPositive
    q11EdgeS004G034082F00LogDown_exact q11EdgeS004G034082F00LogUp_exact q11EdgeS004G034082F00LogY_exact q11EdgeS004G034082F00LogH0_exact q11EdgeS004G034082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F00LogDown = N3.frac (421907798369) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G034082F00LogUp = N3.frac (843815596739) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082F00LogY = N3.frac (-127848015519) (971663612257) := rfl
  have hBridge7 : q11EdgeS004G034082F00LogH0 = N3.frac (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724) (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695) := rfl
  have hBridge8 : q11EdgeS004G034082F00LogP6 = N3.frac (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161) (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (421907798369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421907798368 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (971663612257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 971663612256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-127848015519 : Int) * 1 < (0 : Int) * 971663612257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127848015518 rfl
  have hBridge16 : q11EdgeS004G034082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082F00LogY) = N3.frac (127848015519) (971663612257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-127848015519) (971663612257))
  have hInt18 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-127848015519 : Int) * (41499924328176506149598249828516100512984826966272914983310292994772095366998296630071988730491150128122381457641840856724 : Int) * (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) = (-5305682969546035607185035979691365507125448018995589324375621964788059834348146228008009017303025670072349062927831910994178207499756 : Int) * 971663612257 * 41259321449212982933476572008421620980694720962251606910809495333876526668287587168568659702977133120322814966353790488695 := rfl
  have hBridge22 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0) = N3.frac (-5305682969546035607185035979691365507125448018995589324375621964788059834348146228008009017303025670072349062927831910994178207499756) (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5305682969546035607185035979691365507125448018995589324375621964788059834348146228008009017303025670072349062927831910994178207499756 : Int) * (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) = (-10611365939092071214370071959382731014250896037991178648751243929576119668696292456016018034606051340144698125855663821988356414999512 : Int) * 1 * 40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) = N3.frac (-10611365939092071214370071959382731014250896037991178648751243929576119668696292456016018034606051340144698125855663821988356414999512) (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (688188180355149849668781969442605024044832537528983046655888085258976154939371066301318505352049878552943300089041728367347759393497449291200196610422194657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127848015519 : Int) * (19068998938238551188861086711735705171361994935340631993657722802674517970098761847044030855164044575584652498862188135656867088300161 : Int) * (688188180355149849668781969442605024044832537528983046655888085258976154939371066301318505352049878552943300089041728367347759393497449291200196610422194657 : Int) = (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * 971663612257 * 708257643565155587273898020082708657493264667559881852499585472967760666112766374861774227902828887639682729999817330565420726528333061188483201 := rfl
  have hBridge32 : ((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) = N3.frac (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559) (688188180355149849668781969442605024044832537528983046655888085258976154939371066301318505352049878552943300089041728367347759393497449291200196610422194657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (971663612257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-127848015519 : Int) * (-127848015519 : Int) * (944130175384321640634049 : Int) = (16345115072146464839361 : Int) * 971663612257 * 971663612257 := rfl
  have hBridge37 : (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) = N3.frac (16345115072146464839361) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082F00LogY ^ 2) = (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogY) := pow_two q11EdgeS004G034082F00LogY
  have hBridge39 : (q11EdgeS004G034082F00LogY ^ 2) = N3.frac (16345115072146464839361) (944130175384321640634049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 944130175384321640634049 - (16345115072146464839361 : Int) * 1) * (944130175384321640634049 : Int) = (927785060312175175794688 : Int) * 1 * 944130175384321640634049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2)) = N3.frac (927785060312175175794688) (944130175384321640634049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (688188180355149849668781969442605024044832537528983046655888085258976154939371066301318505352049878552943300089041728367347759393497449291200196610422194657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (944130175384321640634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (676274023502132053491043660548319562557605008904134085602360758601635444144646680836713990072375308371767012717891895288917539574867986565068639783232733184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (927785060312175175794688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * 944130175384321640634049 * (676274023502132053491043660548319562557605008904134085602360758601635444144646680836713990072375308371767012717891895288917539574867986565068639783232733184 : Int) = (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * 688188180355149849668781969442605024044832537528983046655888085258976154939371066301318505352049878552943300089041728367347759393497449291200196610422194657 * (927785060312175175794688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))) = N3.frac (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559) (676274023502132053491043660548319562557605008904134085602360758601635444144646680836713990072375308371767012717891895288917539574867986565068639783232733184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (676274023502132053491043660548319562557605008904134085602360758601635444144646680836713990072375308371767012717891895288917539574867986565068639783232733184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * (338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 : Int) = (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * 1 * 676274023502132053491043660548319562557605008904134085602360758601635444144646680836713990072375308371767012717891895288917539574867986565068639783232733184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2)))) = N3.frac (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559) (338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G034082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G034082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((843815596739 : Int) * 549755813888 - (421907798369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G034082F00LogUp - q11EdgeS004G034082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (843815596738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (421907798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (843815596738 : Int) = (1 : Int) * 1099511627776 * (421907798369 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082F00LogUp - q11EdgeS004G034082F00LogDown) / q11EdgeS004G034082F00LogDown) = N3.frac (1) (843815596738) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10611365939092071214370071959382731014250896037991178648751243929576119668696292456016018034606051340144698125855663821988356414999512 : Int) * 338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 - (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * 40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615) * (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) = (-4922533394031635684273545386272399483716570074915134664018367912660069547290034850840868278433574825368596334886735493455186692924575087178939696096067016873 : Int) * 40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 * 338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) = N3.frac (-4922533394031635684273545386272399483716570074915134664018367912660069547290034850840868278433574825368596334886735493455186692924575087178939696096067016873) (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4922533394031635684273545386272399483716570074915134664018367912660069547290034850840868278433574825368596334886735493455186692924575087178939696096067016873 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560) * (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 : Int) = (3218646507432373887317731517710212010576943920329341601073618358376258457639240694862405160716082212245186989995971040046872827536178132862048984191203492538111319654187431 : Int) * 18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogK : Rat) * L2.lo)) = N3.frac (3218646507432373887317731517710212010576943920329341601073618358376258457639240694862405160716082212245186989995971040046872827536178132862048984191203492538111319654187431) (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10611365939092071214370071959382731014250896037991178648751243929576119668696292456016018034606051340144698125855663821988356414999512 : Int) * 338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 + (2437933672187716814917588113857191114174696882860228520676420454450531948147030882583570361047327612190154421172755158609756820763919326858198559 : Int) * 40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615) * (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) = (-4922533393763462980332896536631464791192279052355918006903742775385663297300476336544694881349382085653390297545818507126183625477501836894908570141665175383 : Int) * 40090181318615007166883938288984525667161171431552055311059979056089652165328910156726186659315753864762820208137945982489553021934615 * 338137011751066026745521830274159781278802504452067042801180379300817722072323340418356995036187654185883506358945947644458769787433993282534319891616366592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) = N3.frac (-4922533393763462980332896536631464791192279052355918006903742775385663297300476336544694881349382085653390297545818507126183625477501836894908570141665175383) (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843815596738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4922533393763462980332896536631464791192279052355918006903742775385663297300476336544694881349382085653390297545818507126183625477501836894908570141665175383 : Int) * 843815596738 + (1 : Int) * 18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560) * (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) = (-4922533393741423170073163850321503558657383598302730190908918381135092325506511535815849664810955051268935557502715541418576535422921712876877575956020242263 : Int) * 18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 * 843815596738 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogUp - q11EdgeS004G034082F00LogDown) / q11EdgeS004G034082F00LogDown)) = N3.frac (-4922533393741423170073163850321503558657383598302730190908918381135092325506511535815849664810955051268935557502715541418576535422921712876877575956020242263) (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4922533393741423170073163850321503558657383598302730190908918381135092325506511535815849664810955051268935557502715541418576535422921712876877575956020242263 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560) * (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 : Int) = (3218646507460050709432311113551602793836545282424949438466468466023159424650284060112959582881433424295499955538286610399167838679946391496940286028645259610943251987381849 : Int) * 18597535646308631471003700665078787970334137744863687354064920861544974713977783723009634726990320980223592849742027120445232338308869630539387594038900162560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogUp - q11EdgeS004G034082F00LogDown) / q11EdgeS004G034082F00LogDown)) + ((q11EdgeS004G034082F00LogK : Rat) * L2.hi)) = N3.frac (3218646507460050709432311113551602793836545282424949438466468466023159424650284060112959582881433424295499955538286610399167838679946391496940286028645259610943251987381849) (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1995343278120 : Int) * 1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 ≤ (3218646507432373887317731517710212010576943920329341601073618358376258457639240694862405160716082212245186989995971040046872827536178132862048984191203492538111319654187431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 575848240500434985959139266274188355699268009129655100191215203071928672146113122816751840287343596386796742027980681550505095393256505366633692940326789667083673409683456 rfl
  have hInt115 : (3218646507432373887317731517710212010576943920329341601073618358376258457639240694862405160716082212245186989995971040046872827536178132862048984191203492538111319654187431 : Int) * 1099511627776 < ((1995343278120 : Int)+1) * 1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197750968932990103972701693759112804191301462693435200756443417909762184213157328062310309427156924340703491597624627024670412944610242540946453280729210332916326590316543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogK : Rat) * L2.lo))) = N3.frac (1995343278120) 1099511627776 := root129_rdn_cert (1995343278120 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1995343278138 : Int)-1) * 1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 < (3218646507460050709432311113551602793836545282424949438466468466023159424650284060112959582881433424295499955538286610399167838679946391496940286028645259610943251987381849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855649415000414262601623363195973456168146820092861826901925926563952008800522259373101083314989897688484136714423915821219063819824743047108265041651455409163806466637823 rfl
  have hInt119 : (3218646507460050709432311113551602793836545282424949438466468466023159424650284060112959582881433424295499955538286610399167838679946391496940286028645259610943251987381849 : Int) * 1099511627776 ≤ (1995343278138 : Int) * 1773599209433425089931840960033301159890569471823090300947658620981690856359270450879062149714500520727500233625605308575175508337866747907580146221056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 917949794433010827330217596837327703722422651730228474045732694417738847558748191505961066399510623039016096911181392753956444518042004860471881179404544590836193533362176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogUp - q11EdgeS004G034082F00LogDown) / q11EdgeS004G034082F00LogDown)) + ((q11EdgeS004G034082F00LogK : Rat) * L2.hi))) = N3.frac (1995343278138) 1099511627776 := root129_rup_cert (1995343278138 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082F00LogPositive.lo = N3.frac (249417909765) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G034082F00LogPositive.hi = N3.frac (997671639069) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1995343278120 : Int) * 137438953472 = (249417909765 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogK : Rat) * L2.lo))) = q11EdgeS004G034082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1995343278138 : Int) * 549755813888 = (997671639069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082F00LogY * q11EdgeS004G034082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F00LogY) * q11EdgeS004G034082F00LogP6) / ((1 : Rat) - (q11EdgeS004G034082F00LogY ^ 2))))) + ((q11EdgeS004G034082F00LogUp - q11EdgeS004G034082F00LogDown) / q11EdgeS004G034082F00LogDown)) + ((q11EdgeS004G034082F00LogK : Rat) * L2.hi))) = q11EdgeS004G034082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082F00LogValue : QI := ⟨((249417909765 : Rat) / 137438953472), ((997671639069 : Rat) / 549755813888)⟩
theorem q11EdgeS004G034082F00LogValue_exact : logI q11EdgeS004G034082F00LogArgument = q11EdgeS004G034082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082F00LogArgument q11EdgeS004G034082F00LogK q11EdgeS004G034082F00LogPositive q11EdgeS004G034082F00LogValue q11EdgeS004G034082F00LogK_exact q11EdgeS004G034082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F00LogArgument = N3.frac (434538891625103259748257650149920827278521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (434538891625103259748257650149920827278521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434538891625103259748257650149920827278520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F00LogPositive.lo = N3.frac (249417909765) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G034082F00LogPositive.hi = N3.frac (997671639069) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G034082F00LogValue.lo = N3.frac (249417909765) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G034082F00LogValue.hi = N3.frac (997671639069) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (249417909765 : Int) * 137438953472 = (249417909765 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G034082F00LogPositive.lo = q11EdgeS004G034082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (997671639069 : Int) * 549755813888 = (997671639069 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G034082F00LogPositive.hi = q11EdgeS004G034082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082F00AtanMagnitude : Rat := ((201460159184137584263 : Rat) / 87726297830000000000)
def q11EdgeS004G034082F00AtanReduced : Rat := ((87726297830000000000 : Rat) / 201460159184137584263)
def q11EdgeS004G034082F00AtanRatio : Rat := ((-26007563524137584263 : Rat) / 490646616198275168526)
def q11EdgeS004G034082F00AtanDown : Rat := ((-7285186925 : Rat) / 137438953472)
def q11EdgeS004G034082F00AtanUp : Rat := ((-58281495399 : Rat) / 1099511627776)
def q11EdgeS004G034082F00AtanIndex : Nat := 2
theorem q11EdgeS004G034082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082F00AtanArgument = q11EdgeS004G034082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082F00AtanArgument = N3.frac (201460159184137584263) (87726297830000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (0 : Int) * 87726297830000000000 ≤ (201460159184137584263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201460159184137584263 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082F00AtanMagnitude = N3.frac (201460159184137584263) (87726297830000000000) := rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201460159184137584263 : Int) * 87726297830000000000 = (201460159184137584263 : Int) * 87726297830000000000 := rfl
  have hBridge11 : q11EdgeS004G034082F00AtanArgument = q11EdgeS004G034082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082F00AtanMagnitude = q11EdgeS004G034082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G034082F00AtanMagnitude = N3.frac (201460159184137584263) (87726297830000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (1 : Int) * 87726297830000000000 < (201460159184137584263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113733861354137584262 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87726297830000000000 * (201460159184137584263 : Int) = (87726297830000000000 : Int) * 1 * (201460159184137584263 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082F00AtanMagnitude) = N3.frac (87726297830000000000) (201460159184137584263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082F00AtanReduced = N3.frac (87726297830000000000) (201460159184137584263) := rfl
  have hInt14 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87726297830000000000 : Int) * 201460159184137584263 = (87726297830000000000 : Int) * 201460159184137584263 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082F00AtanMagnitude) = q11EdgeS004G034082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082F00AtanIndex_exact : atIdx q11EdgeS004G034082F00AtanReduced = q11EdgeS004G034082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G034082F00AtanReduced = N3.frac (87726297830000000000) (201460159184137584263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (201460159184137584263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201460159184137584262 rfl
  have hInt12 : (1 : Int) * 201460159184137584263 ≤ (87726297830000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500350223455862415737 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (201460159184137584263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201460159184137584262 rfl
  have hInt24 : (3 : Int) * 201460159184137584263 ≤ (87726297830000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97429905087587247211 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (201460159184137584263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201460159184137584262 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (87726297830000000000 : Int) * 8 < (5 : Int) * 201460159184137584263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305490413280687921314 rfl
  have hBridge37 : q11EdgeS004G034082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G034082F00AtanIndex]
theorem q11EdgeS004G034082F00AtanRatio_exact : (q11EdgeS004G034082F00AtanReduced - (q11EdgeS004G034082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082F00AtanReduced * ((q11EdgeS004G034082F00AtanIndex : Rat) / 4)) = q11EdgeS004G034082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G034082F00AtanReduced = N3.frac (87726297830000000000) (201460159184137584263) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G034082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G034082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402920318368275168526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87726297830000000000 : Int) * 2 - (1 : Int) * 201460159184137584263) * (402920318368275168526 : Int) = (-26007563524137584263 : Int) * 201460159184137584263 * 2 := rfl
  have hBridge16 : (q11EdgeS004G034082F00AtanReduced - ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-26007563524137584263) (402920318368275168526) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87726297830000000000 : Int) * (1 : Int) * (201460159184137584263 : Int) = (43863148915000000000 : Int) * 201460159184137584263 * 2 := rfl
  have hBridge22 : (q11EdgeS004G034082F00AtanReduced * ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (43863148915000000000) (201460159184137584263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 201460159184137584263 + (43863148915000000000 : Int) * 1) * (201460159184137584263 : Int) = (245323308099137584263 : Int) * 1 * 201460159184137584263 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082F00AtanReduced * ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (245323308099137584263) (201460159184137584263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (402920318368275168526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201460159184137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490646616198275168526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245323308099137584263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-26007563524137584263 : Int) * 201460159184137584263 * (490646616198275168526 : Int) = (-26007563524137584263 : Int) * 402920318368275168526 * (245323308099137584263 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082F00AtanReduced - ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F00AtanReduced * ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26007563524137584263) (490646616198275168526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082F00AtanRatio = N3.frac (-26007563524137584263) (490646616198275168526) := rfl
  have hInt35 : (490646616198275168526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (490646616198275168526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-26007563524137584263 : Int) * 490646616198275168526 = (-26007563524137584263 : Int) * 490646616198275168526 := rfl
  have hBridge38 : ((q11EdgeS004G034082F00AtanReduced - ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F00AtanReduced * ((q11EdgeS004G034082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082F00AtanDown_exact : rdn q11EdgeS004G034082F00AtanRatio = q11EdgeS004G034082F00AtanDown := by
  have hBridge1 : q11EdgeS004G034082F00AtanRatio = N3.frac (-26007563524137584263) (490646616198275168526) := rfl
  have hInt2 : 0 < (490646616198275168526 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-58281495400 : Int) * 490646616198275168526 ≤ (-26007563524137584263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73101382790802491312 rfl
  have hInt4 : (-26007563524137584263 : Int) * 1099511627776 < ((-58281495400 : Int)+1) * 490646616198275168526 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417545233407472677213 rfl
  have hBridge5 : (rdn q11EdgeS004G034082F00AtanRatio) = N3.frac (-58281495400) 1099511627776 := root129_rdn_cert (-58281495400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-58281495400 : Int) * 137438953472 = (-7285186925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082F00AtanRatio) = q11EdgeS004G034082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082F00AtanUp_exact : rup q11EdgeS004G034082F00AtanRatio = q11EdgeS004G034082F00AtanUp := by
  have hBridge1 : q11EdgeS004G034082F00AtanRatio = N3.frac (-26007563524137584263) (490646616198275168526) := rfl
  have hInt2 : 0 < (490646616198275168526 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-58281495399 : Int)-1) * 490646616198275168526 < (-26007563524137584263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73101382790802491311 rfl
  have hInt4 : (-26007563524137584263 : Int) * 1099511627776 ≤ (-58281495399 : Int) * 490646616198275168526 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417545233407472677214 rfl
  have hBridge5 : (rup q11EdgeS004G034082F00AtanRatio) = N3.frac (-58281495399) 1099511627776 := root129_rup_cert (-58281495399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F00AtanUp = N3.frac (-58281495399) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-58281495399 : Int) * 1099511627776 = (-58281495399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082F00AtanRatio) = q11EdgeS004G034082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082F00AtanH0 : Rat := ((1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS004G034082F00AtanH1 : Rat := ((29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS004G034082F00AtanH2 : Rat := ((4661457176597504140913463580640526914310503668852075134542994582704797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G034082F00AtanH3 : Rat := ((35247362387861427419394194656874703694680918319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G034082F00AtanH4 : Rat := ((207306459709474670801999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G034082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F00AtanP1 : Rat := ((53073948532190955625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G034082F00AtanP2 : Rat := ((2816844012797654493050328249050719140625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G034082F00AtanP3 : Rat := ((149501034158432956103462957288078029114371156042697509765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G034082F00AtanP4 : Rat := ((7934610192433992709423678176229301948089425522453771368329454462475738525390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G034082F00AtanP5 : Rat := ((421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G034082F00AtanP6 : Rat := ((22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G034082F00AtanH6_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 6 0 = q11EdgeS004G034082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082F00AtanH5_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 5 1 = q11EdgeS004G034082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53073948532190955625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH6)) = q11EdgeS004G034082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F00AtanDown ^ 2) 5 0 q11EdgeS004G034082F00AtanH6 q11EdgeS004G034082F00AtanH5 q11EdgeS004G034082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e18d8a42359b3f06 : q11EdgeS004G034082F00AtanH4 = N3.frac (207306459709474670801999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanH4_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 4 2 = q11EdgeS004G034082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH4 = N3.frac (207306459709474670801999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e18d8a42359b3f06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53073948532190955625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-53073948532190955625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH5) = N3.frac (-53073948532190955625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-53073948532190955625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207306459709474670801999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH5)) = N3.frac (207306459709474670801999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207306459709474670801999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207306459709474670801999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH5)) = q11EdgeS004G034082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F00AtanDown ^ 2) 4 1 q11EdgeS004G034082F00AtanH5 q11EdgeS004G034082F00AtanH4 q11EdgeS004G034082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a329888da60f0652 : q11EdgeS004G034082F00AtanH3 = N3.frac (35247362387861427419394194656874703694680918319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanH3_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 3 3 = q11EdgeS004G034082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH3 = N3.frac (35247362387861427419394194656874703694680918319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a329888da60f0652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F00AtanH4 = N3.frac (207306459709474670801999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e18d8a42359b3f06
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-53073948532190955625 : Int) * (207306459709474670801999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-11002572373011376685483298142900132970294375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH4) = N3.frac (-11002572373011376685483298142900132970294375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-11002572373011376685483298142900132970294375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35247362387861427419394194656874703694680918319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH4)) = N3.frac (35247362387861427419394194656874703694680918319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35247362387861427419394194656874703694680918319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35247362387861427419394194656874703694680918319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH4)) = q11EdgeS004G034082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F00AtanDown ^ 2) 3 2 q11EdgeS004G034082F00AtanH4 q11EdgeS004G034082F00AtanH3 q11EdgeS004G034082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_998aa3da82a9f9ee : q11EdgeS004G034082F00AtanH2 = N3.frac (4661457176597504140913463580640526914310503668852075134542994582704797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanH2_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 2 4 = q11EdgeS004G034082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH2 = N3.frac (4661457176597504140913463580640526914310503668852075134542994582704797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_998aa3da82a9f9ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F00AtanH3 = N3.frac (35247362387861427419394194656874703694680918319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a329888da60f0652
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53073948532190955625 : Int) * (35247362387861427419394194656874703694680918319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1870716697268840702519356637124819979426320470615809561641178594375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH3) = N3.frac (-1870716697268840702519356637124819979426320470615809561641178594375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1870716697268840702519356637124819979426320470615809561641178594375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4661457176597504140913463580640526914310503668852075134542994582704797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH3)) = N3.frac (4661457176597504140913463580640526914310503668852075134542994582704797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4661457176597504140913463580640526914310503668852075134542994582704797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4661457176597504140913463580640526914310503668852075134542994582704797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH3)) = q11EdgeS004G034082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F00AtanDown ^ 2) 2 3 q11EdgeS004G034082F00AtanH3 q11EdgeS004G034082F00AtanH2 q11EdgeS004G034082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c90741fa3ea21f80 : q11EdgeS004G034082F00AtanH1 = N3.frac (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanH1_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 1 5 = q11EdgeS004G034082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH1 = N3.frac (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c90741fa3ea21f80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F00AtanH2 = N3.frac (4661457176597504140913463580640526914310503668852075134542994582704797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_998aa3da82a9f9ee
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53073948532190955625 : Int) * (4661457176597504140913463580640526914310503668852075134542994582704797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-49480387655149620224613190664287995110486479140980738176856462172698565989484002540326625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH2) = N3.frac (-49480387655149620224613190664287995110486479140980738176856462172698565989484002540326625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-49480387655149620224613190664287995110486479140980738176856462172698565989484002540326625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH2)) = N3.frac (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH2)) = q11EdgeS004G034082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F00AtanDown ^ 2) 1 4 q11EdgeS004G034082F00AtanH2 q11EdgeS004G034082F00AtanH1 q11EdgeS004G034082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5f178b3309ba096 : q11EdgeS004G034082F00AtanH0 = N3.frac (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanH0_exact : hsum (-q11EdgeS004G034082F00AtanDown ^ 2) 0 6 = q11EdgeS004G034082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge8 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (-53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F00AtanH0 = N3.frac (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e5f178b3309ba096
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F00AtanH1 = N3.frac (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c90741fa3ea21f80
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53073948532190955625 : Int) * (29360226520673993250276071435746109205070088454410973880382421275381181449343689692982472991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1558263151251719452121464487974296593612698853706667868013030282771309723417473862561228483207543625456042024375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH1) = N3.frac (-1558263151251719452121464487974296593612698853706667868013030282771309723417473862561228483207543625456042024375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1558263151251719452121464487974296593612698853706667868013030282771309723417473862561228483207543625456042024375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH1)) = N3.frac (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F00AtanDown ^ 2)) * q11EdgeS004G034082F00AtanH1)) = q11EdgeS004G034082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F00AtanDown ^ 2) 0 5 q11EdgeS004G034082F00AtanH1 q11EdgeS004G034082F00AtanH0 q11EdgeS004G034082F00AtanH1_exact hBridge33
theorem q11EdgeS004G034082F00AtanP0_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e5cabe57ccc9526 : q11EdgeS004G034082F00AtanP1 = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanP1_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP1 = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9e5cabe57ccc9526
  have hBridge2 : q11EdgeS004G034082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge10 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53073948532190955625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00AtanP0 * (q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53073948532190955625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (53073948532190955625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F00AtanP0 * (q11EdgeS004G034082F00AtanDown ^ 2)) = q11EdgeS004G034082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00AtanDown ^ 2) 0 q11EdgeS004G034082F00AtanP0 q11EdgeS004G034082F00AtanP1 q11EdgeS004G034082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_135d1707dd52721d : q11EdgeS004G034082F00AtanP2 = N3.frac (2816844012797654493050328249050719140625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanP2_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP2 = N3.frac (2816844012797654493050328249050719140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_135d1707dd52721d
  have hBridge2 : q11EdgeS004G034082F00AtanP1 = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9e5cabe57ccc9526
  have hBridge3 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge10 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53073948532190955625 : Int) * (53073948532190955625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2816844012797654493050328249050719140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00AtanP1 * (q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (2816844012797654493050328249050719140625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2816844012797654493050328249050719140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2816844012797654493050328249050719140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F00AtanP1 * (q11EdgeS004G034082F00AtanDown ^ 2)) = q11EdgeS004G034082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00AtanDown ^ 2) 1 q11EdgeS004G034082F00AtanP1 q11EdgeS004G034082F00AtanP2 q11EdgeS004G034082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dc07d309892358b2 : q11EdgeS004G034082F00AtanP3 = N3.frac (149501034158432956103462957288078029114371156042697509765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanP3_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP3 = N3.frac (149501034158432956103462957288078029114371156042697509765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dc07d309892358b2
  have hBridge2 : q11EdgeS004G034082F00AtanP2 = N3.frac (2816844012797654493050328249050719140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_135d1707dd52721d
  have hBridge3 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge10 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2816844012797654493050328249050719140625 : Int) * (53073948532190955625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (149501034158432956103462957288078029114371156042697509765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00AtanP2 * (q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (149501034158432956103462957288078029114371156042697509765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149501034158432956103462957288078029114371156042697509765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (149501034158432956103462957288078029114371156042697509765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F00AtanP2 * (q11EdgeS004G034082F00AtanDown ^ 2)) = q11EdgeS004G034082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00AtanDown ^ 2) 2 q11EdgeS004G034082F00AtanP2 q11EdgeS004G034082F00AtanP3 q11EdgeS004G034082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72415706c670e11f : q11EdgeS004G034082F00AtanP4 = N3.frac (7934610192433992709423678176229301948089425522453771368329454462475738525390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanP4_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP4 = N3.frac (7934610192433992709423678176229301948089425522453771368329454462475738525390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_72415706c670e11f
  have hBridge2 : q11EdgeS004G034082F00AtanP3 = N3.frac (149501034158432956103462957288078029114371156042697509765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dc07d309892358b2
  have hBridge3 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge10 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149501034158432956103462957288078029114371156042697509765625 : Int) * (53073948532190955625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (7934610192433992709423678176229301948089425522453771368329454462475738525390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00AtanP3 * (q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (7934610192433992709423678176229301948089425522453771368329454462475738525390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7934610192433992709423678176229301948089425522453771368329454462475738525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (7934610192433992709423678176229301948089425522453771368329454462475738525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F00AtanP3 * (q11EdgeS004G034082F00AtanDown ^ 2)) = q11EdgeS004G034082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00AtanDown ^ 2) 3 q11EdgeS004G034082F00AtanP3 q11EdgeS004G034082F00AtanP4 q11EdgeS004G034082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96d6d32bea5feaee : q11EdgeS004G034082F00AtanP5 = N3.frac (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanP5_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP5 = N3.frac (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_96d6d32bea5feaee
  have hBridge2 : q11EdgeS004G034082F00AtanP4 = N3.frac (7934610192433992709423678176229301948089425522453771368329454462475738525390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_72415706c670e11f
  have hBridge3 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge10 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7934610192433992709423678176229301948089425522453771368329454462475738525390625 : Int) * (53073948532190955625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00AtanP4 * (q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F00AtanP4 * (q11EdgeS004G034082F00AtanDown ^ 2)) = q11EdgeS004G034082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00AtanDown ^ 2) 4 q11EdgeS004G034082F00AtanP4 q11EdgeS004G034082F00AtanP5 q11EdgeS004G034082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9202b95fff71661e : q11EdgeS004G034082F00AtanP6 = N3.frac (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanP6_exact : (q11EdgeS004G034082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G034082F00AtanP6 = N3.frac (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9202b95fff71661e
  have hBridge2 : q11EdgeS004G034082F00AtanP5 = N3.frac (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_96d6d32bea5feaee
  have hBridge3 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7285186925 : Int) * (-7285186925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53073948532190955625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F00AtanDown ^ 2) = (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanDown) := pow_two q11EdgeS004G034082F00AtanDown
  have hBridge10 : (q11EdgeS004G034082F00AtanDown ^ 2) = N3.frac (53073948532190955625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (421121092976239503315643130256399039279126232408969805758543792406321527978062700142765045166015625 : Int) * (53073948532190955625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F00AtanP5 * (q11EdgeS004G034082F00AtanDown ^ 2)) = N3.frac (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F00AtanP5 * (q11EdgeS004G034082F00AtanDown ^ 2)) = q11EdgeS004G034082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F00AtanDown ^ 2) 5 q11EdgeS004G034082F00AtanP5 q11EdgeS004G034082F00AtanP6 q11EdgeS004G034082F00AtanP5_exact hBridge19
def q11EdgeS004G034082F00AtanSeries : QI := ⟨((-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825 : Rat) / (9009 * 2 ^ 481)), ((-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS004G034082F00AtanShifted : QI := ⟨((11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G034082F00AtanPositive : QI := ⟨((6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127 : Rat) / (859165191650390625 * 2 ^ 481)), ((31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G034082F00AtanValue : QI := ⟨((637774945699 : Rat) / 549755813888), ((159443736425 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f743a1314001aa2d : q11EdgeS004G034082F00AtanSeries.lo = N3.frac (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59b5cca325258e21 : q11EdgeS004G034082F00AtanSeries.hi = N3.frac (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanSeries_exact : atser q11EdgeS004G034082F00AtanRatio = q11EdgeS004G034082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082F00AtanRatio q11EdgeS004G034082F00AtanDown q11EdgeS004G034082F00AtanUp q11EdgeS004G034082F00AtanH0 q11EdgeS004G034082F00AtanP6 q11EdgeS004G034082F00AtanSeries
    q11EdgeS004G034082F00AtanDown_exact q11EdgeS004G034082F00AtanUp_exact q11EdgeS004G034082F00AtanH0_exact q11EdgeS004G034082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F00AtanDown = N3.frac (-7285186925) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G034082F00AtanUp = N3.frac (-58281495399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082F00AtanH0 = N3.frac (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e5f178b3309ba096
  have hBridge7 : q11EdgeS004G034082F00AtanP6 = N3.frac (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9202b95fff71661e
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7285186925 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7285186924 rfl
  have hBridge11 : q11EdgeS004G034082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-7285186925 : Int) * (1665042706947709101721546430372836516817047659693202178621743276427573245186712345089470419138572640644502038864457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-12130147358222057006565305045332611467478098227498766023076638638136817315314055960181897852682599164786049826671183983624725 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanH0) = N3.frac (-12130147358222057006565305045332611467478098227498766023076638638136817315314055960181897852682599164786049826671183983624725) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082F00AtanDown) = N3.frac (7285186925) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7285186925) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7285186925 : Int) * (22350559214440937539389647770212822780569659129599678945134540542305952536320117153772067008504717965185642242431640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) = N3.frac (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) / (13 : Rat)) = N3.frac (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-12130147358222057006565305045332611467478098227498766023076638638136817315314055960181897852682599164786049826671183983624725 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanH0) - (((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) / (13 : Rat))) = N3.frac (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-12130147358222057006565305045332611467478098227498766023076638638136817315314055960181897852682599164786049826671183983624725 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (162828001755483389346703134415909860988348224742666461535291947124689734767269905103128477000582435120783046062290668487548828125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-2978716068470355800205111321600539656001833570069645076126181054563409621826578318713453971360006157020765060365471644853658874468636278067962256575 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanH0) + (((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) / (13 : Rat))) = N3.frac (-2978716068470355800205111321600539656001833570069645076126181054563409621826578318713453971360006157020765060365471644853658874468636278067962256575) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58281495399 : Int) * 137438953472 - (-7285186925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G034082F00AtanUp - q11EdgeS004G034082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2978716068470355800205111321600539656001833570069645076126181054563409621826578318713453971360006157020765060365471644853658874468636278067962256575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanH0) + (((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F00AtanUp - q11EdgeS004G034082F00AtanDown)) = N3.frac (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082F00AtanSeries.lo = N3.frac (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f743a1314001aa2d
  have hBridge53 : q11EdgeS004G034082F00AtanSeries.hi = N3.frac (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_59b5cca325258e21
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanH0) - (((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) / (13 : Rat))) = q11EdgeS004G034082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082F00AtanDown * q11EdgeS004G034082F00AtanH0) + (((-q11EdgeS004G034082F00AtanDown) * q11EdgeS004G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F00AtanUp - q11EdgeS004G034082F00AtanDown)) = q11EdgeS004G034082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6131205caca72b1d : q11EdgeS004G034082F00AtanShifted.lo = N3.frac (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bf5121bb1b55aca : q11EdgeS004G034082F00AtanShifted.hi = N3.frac (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanShifted_exact : atanS q11EdgeS004G034082F00AtanReduced = q11EdgeS004G034082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082F00AtanReduced q11EdgeS004G034082F00AtanRatio q11EdgeS004G034082F00AtanIndex q11EdgeS004G034082F00AtanSeries q11EdgeS004G034082F00AtanShifted
    q11EdgeS004G034082F00AtanIndex_exact q11EdgeS004G034082F00AtanRatio_exact q11EdgeS004G034082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082F00AtanSeries.lo = N3.frac (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f743a1314001aa2d
  have hBridge9 : q11EdgeS004G034082F00AtanSeries.hi = N3.frac (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_59b5cca325258e21
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-2978716068470356025884721754700517290532377870520712405976820547899125309741217033533426358796094629956834183172726722258960716803502801810638037825 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G034082F00AtanSeries.lo) = N3.frac (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-2978716068419198846555274427249298576429466125929082927544680676398753799917059730068035206584649475959200248161277038938417843242048674739273276607 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G034082F00AtanSeries.hi) = N3.frac (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082F00AtanShifted.lo = N3.frac (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6131205caca72b1d
  have hBridge21 : q11EdgeS004G034082F00AtanShifted.hi = N3.frac (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bf5121bb1b55aca
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G034082F00AtanSeries.lo) = q11EdgeS004G034082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G034082F00AtanSeries.hi) = q11EdgeS004G034082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_747230b077e70097 : q11EdgeS004G034082F00AtanPositive.lo = N3.frac (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04218653b13c500c : q11EdgeS004G034082F00AtanPositive.hi = N3.frac (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F00AtanPositive_exact : atanP q11EdgeS004G034082F00AtanMagnitude = q11EdgeS004G034082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082F00AtanMagnitude q11EdgeS004G034082F00AtanReduced q11EdgeS004G034082F00AtanShifted q11EdgeS004G034082F00AtanPositive
    q11EdgeS004G034082F00AtanReduced_exact q11EdgeS004G034082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F00AtanMagnitude = N3.frac (201460159184137584263) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (1 : Int) * 87726297830000000000 < (201460159184137584263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113733861354137584262 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082F00AtanShifted.lo = N3.frac (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6131205caca72b1d
  have hBridge24 : q11EdgeS004G034082F00AtanShifted.hi = N3.frac (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bf5121bb1b55aca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2203023862524678158015882454226094980379982488097474121638569415935414015147963623241987190331383487477210487080678376008470735653401200925552847547914215840929137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F00AtanShifted.hi) = N3.frac (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (11015119312598997146039449982831480712576513200242484806434501421930321647385393833390225649207929623941456330602000430277672512950233719355788270883668685708776651 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F00AtanShifted.lo) = N3.frac (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082F00AtanPositive.lo = N3.frac (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_747230b077e70097
  have hBridge46 : q11EdgeS004G034082F00AtanPositive.hi = N3.frac (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04218653b13c500c
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F00AtanShifted.hi) = q11EdgeS004G034082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F00AtanShifted.lo) = q11EdgeS004G034082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082F00AtanValue_exact : atanI q11EdgeS004G034082F00AtanArgument = q11EdgeS004G034082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082F00AtanArgument q11EdgeS004G034082F00AtanMagnitude q11EdgeS004G034082F00AtanPositive q11EdgeS004G034082F00AtanValue
    q11EdgeS004G034082F00AtanMagnitude_exact q11EdgeS004G034082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F00AtanArgument = N3.frac (201460159184137584263) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (0 : Int) * 87726297830000000000 ≤ (201460159184137584263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201460159184137584263 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F00AtanPositive.lo = N3.frac (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_747230b077e70097
  have hBridge10 : q11EdgeS004G034082F00AtanPositive.hi = N3.frac (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04218653b13c500c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1275549891398 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4747963506183342559766125476390260671035712966736654324669252373241978046806308825537682990853799752275250305849895484537084746201336454780441644523367785721495552 rfl
  have hInt13 : (6223034541353917161812779514947531316063937808465509357409476840812140111842435777508408370604006225603839371656510355315452981868621904852619681688635726499818127 : Int) * 1099511627776 < ((1275549891398 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 616231876849794573358571148977215839677696584362879728768961938217558313939553843770757729227338699907306003368082471407947528597001131112115155476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G034082F00AtanPositive.lo) = N3.frac (1275549891398) 1099511627776 := root129_rdn_cert (1275549891398 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1275549891400 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23739936028968163467169754076394269422386797640333719462153792582329824360633643422638646642635088590330824862554398560579055809338911859233497258721459158923608063 rfl
  have hInt17 : (31115172706793979453237964747612479197971205698206619501573565100584937338902558528148240564487665508196503981085971687646509982390331258433700182169039465642273589 : Int) * 1099511627776 ≤ (1275549891400 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3081040886197522198453729050443113131180250115163950805037278974967857443095669923903556957770603670581956683535491219146105564652776070229286741278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G034082F00AtanPositive.hi) = N3.frac (1275549891400) 1099511627776 := root129_rup_cert (1275549891400 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082F00AtanValue.lo = N3.frac (637774945699) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G034082F00AtanValue.hi = N3.frac (159443736425) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275549891398 : Int) * 549755813888 = (637774945699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082F00AtanPositive.lo) = q11EdgeS004G034082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1275549891400 : Int) * 137438953472 = (159443736425 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082F00AtanPositive.hi) = q11EdgeS004G034082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082F00 : EV := ⟨⟨((1030479004395 : Rat) / 1099511627776), ((515239502209 : Rat) / 549755813888)⟩, ⟨((249417909765 : Rat) / 274877906944), ((997671639069 : Rat) / 1099511627776)⟩, ⟨((637774945699 : Rat) / 549755813888), ((159443736425 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G034082F00AtU_exact : edge q11EdgeS004G034082F00U q11EdgeS004G034082Y = q11EdgeS004G034082F00 := by
  refine q11Edge082_exact q11EdgeS004G034082F00U q11EdgeS004G034082Y q11EdgeS004G034082F00LogArgument q11EdgeS004G034082F00AtanArgument q11EdgeS004G034082F00LogValue q11EdgeS004G034082F00AtanValue q11EdgeS004G034082F00
    q11EdgeS004G034082F00LogArgument_exact q11EdgeS004G034082F00AtanArgument_exact q11EdgeS004G034082F00LogValue_exact q11EdgeS004G034082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F00U = N3.frac (604380477552412752789) (266039101064644805000) := rfl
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
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (604380477552412752789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604380477552412752789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082F00LogValue.lo = N3.frac (249417909765) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G034082F00LogValue.hi = N3.frac (997671639069) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (249417909765 : Int) * (274877906944 : Int) = (249417909765 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) = N3.frac (249417909765) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (997671639069 : Int) * (1099511627776 : Int) = (997671639069 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) = N3.frac (997671639069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082F00AtanValue.lo = N3.frac (637774945699) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G034082F00AtanValue.hi = N3.frac (159443736425) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((249417909765 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25459997179 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) - (1 : Rat)) = N3.frac (-25459997179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (604380477552412752789 : Int) * (-25459997179 : Int) * (73128271265912846037203025920000 : Int) = (-15387525253527101510651564382231 : Int) * 266039101064644805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) - (1 : Rat))) = N3.frac (-15387525253527101510651564382231) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (637774945699 : Int) * (228525847705977643866259456 : Int) = (262263913288605710311734375 : Int) * 53207820212928961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.lo) = N3.frac (262263913288605710311734375) (228525847705977643866259456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15387525253527101510651564382231 : Int) * 228525847705977643866259456 + (262263913288605710311734375 : Int) * 73128271265912846037203025920000) * (73128271265912846037203025920000 : Int) = (68536926998826725789103435617769 : Int) * 73128271265912846037203025920000 * 228525847705977643866259456 := rfl
  have hBridge57 : ((q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.lo)) = N3.frac (68536926998826725789103435617769) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((997671639069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101839988707 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) - (1 : Rat)) = N3.frac (-101839988707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (604380477552412752789 : Int) * (-101839988707 : Int) * (292513085063651384148812103680000 : Int) = (-61550101008668981744634542753823 : Int) * 266039101064644805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) - (1 : Rat))) = N3.frac (-61550101008668981744634542753823) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (57131461926494410966564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (159443736425 : Int) * (57131461926494410966564864 : Int) = (65565978322254231833203125 : Int) * 53207820212928961 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.hi) = N3.frac (65565978322254231833203125) (57131461926494410966564864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (57131461926494410966564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-61550101008668981744634542753823 : Int) * 57131461926494410966564864 + (65565978322254231833203125 : Int) * 292513085063651384148812103680000) * (292513085063651384148812103680000 : Int) = (274147708001272685241365457246177 : Int) * 292513085063651384148812103680000 * 57131461926494410966564864 := rfl
  have hBridge77 : ((q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.hi)) = N3.frac (274147708001272685241365457246177) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73128271265912846037203025920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1030479004395 : Int) * 73128271265912846037203025920000 ≤ (68536926998826725789103435617769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19499829291621299204230421151744 rfl
  have hInt80 : (68536926998826725789103435617769 : Int) * 1099511627776 < ((1030479004395 : Int)+1) * 73128271265912846037203025920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53628441974291546832972604768255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.lo))) = N3.frac (1030479004395) 1099511627776 := root129_rdn_cert (1030479004395 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (292513085063651384148812103680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1030479004418 : Int)-1) * 292513085063651384148812103680000 < (274147708001272685241365457246177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202158216948313772276825668452351 rfl
  have hInt84 : (274147708001272685241365457246177 : Int) * 1099511627776 ≤ (1030479004418 : Int) * 292513085063651384148812103680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90354868115337611871986435227648 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.hi))) = N3.frac (1030479004418) 1099511627776 := root129_rup_cert (1030479004418 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082F00.g.lo = N3.frac (1030479004395) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1030479004395 : Int) * 1099511627776 = (1030479004395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.lo))) = q11EdgeS004G034082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082F00.g.hi = N3.frac (515239502209) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1030479004418 : Int) * 549755813888 = (515239502209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F00AtanValue.hi))) = q11EdgeS004G034082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082F00.l.lo = N3.frac (249417909765) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (249417909765 : Int) * 274877906944 = (249417909765 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.lo) = q11EdgeS004G034082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082F00.l.hi = N3.frac (997671639069) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (997671639069 : Int) * 1099511627776 = (997671639069 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F00LogValue.hi) = q11EdgeS004G034082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082F00.a.lo = N3.frac (637774945699) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (637774945699 : Int) * 549755813888 = (637774945699 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G034082F00AtanValue.lo = q11EdgeS004G034082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082F00.a.hi = N3.frac (159443736425) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (159443736425 : Int) * 137438953472 = (159443736425 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G034082F00AtanValue.hi = q11EdgeS004G034082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082F00_exact : edge (q11EdgeS004G034082X + frequencyEdge 0) q11EdgeS004G034082Y = q11EdgeS004G034082F00 := by
  rw [q11EdgeS004G034082F00U_exact]
  exact q11EdgeS004G034082F00AtU_exact

end Li2Lean.P0.Q11Data
end
