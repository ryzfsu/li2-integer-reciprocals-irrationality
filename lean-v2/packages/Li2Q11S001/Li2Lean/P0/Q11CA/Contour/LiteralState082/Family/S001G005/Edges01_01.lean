/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082P01U : Rat := ((5076899631184152106103 : Rat) / 2503047160730860422500)
def q11EdgeS001G005082P01LogArgument : Rat := ((25814858904089542534158924094168170569846609 : Rat) / 6265245088842821810324207157176878506250000)
def q11EdgeS001G005082P01AtanArgument : Rat := ((5076899631184152106103 : Rat) / 199872556825000000000)
theorem q11EdgeS001G005082P01U_exact : q11EdgeS001G005082X - pinnedEdge 1 = q11EdgeS001G005082P01U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (12 : Int) * 5006094321461720845000) * (2503047160730860422500 : Int) = (5076899631184152106103 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 1) = N3.frac (5076899631184152106103) (2503047160730860422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P01U = N3.frac (5076899631184152106103) (2503047160730860422500) := rfl
  have hInt9 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076899631184152106103 : Int) * 2503047160730860422500 = (5076899631184152106103 : Int) * 2503047160730860422500 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 1) = q11EdgeS001G005082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P01LogArgument_exact : q11EdgeS001G005082P01U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P01LogArgument := by
  have hBridge1 : q11EdgeS001G005082P01U = N3.frac (5076899631184152106103) (2503047160730860422500) := rfl
  have hInt2 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076899631184152106103 : Int) * (5076899631184152106103 : Int) * (6265245088842821810324207157176878506250000 : Int) = (25774909865117779680078299094168170569846609 : Int) * 2503047160730860422500 * 2503047160730860422500 := rfl
  have hBridge6 : (q11EdgeS001G005082P01U * q11EdgeS001G005082P01U) = N3.frac (25774909865117779680078299094168170569846609) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01U ^ 2) = (q11EdgeS001G005082P01U * q11EdgeS001G005082P01U) := pow_two q11EdgeS001G005082P01U
  have hBridge8 : (q11EdgeS001G005082P01U ^ 2) = N3.frac (25774909865117779680078299094168170569846609) (6265245088842821810324207157176878506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25774909865117779680078299094168170569846609 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 6265245088842821810324207157176878506250000) * (6265245088842821810324207157176878506250000 : Int) = (25814858904089542534158924094168170569846609 : Int) * 6265245088842821810324207157176878506250000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P01U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (25814858904089542534158924094168170569846609) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P01LogArgument = N3.frac (25814858904089542534158924094168170569846609) (6265245088842821810324207157176878506250000) := rfl
  have hInt23 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25814858904089542534158924094168170569846609 : Int) * 6265245088842821810324207157176878506250000 = (25814858904089542534158924094168170569846609 : Int) * 6265245088842821810324207157176878506250000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P01U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P01AtanArgument_exact : q11EdgeS001G005082P01U / q11EdgeS001G005082Y = q11EdgeS001G005082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P01U = N3.frac (5076899631184152106103) (2503047160730860422500) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076899631184152106103 : Int) * 1001218864292344169 * (199872556825000000000 : Int) = (5076899631184152106103 : Int) * 2503047160730860422500 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P01U / q11EdgeS001G005082Y) = N3.frac (5076899631184152106103) (199872556825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P01AtanArgument = N3.frac (5076899631184152106103) (199872556825000000000) := rfl
  have hInt10 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076899631184152106103 : Int) * 199872556825000000000 = (5076899631184152106103 : Int) * 199872556825000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P01U / q11EdgeS001G005082Y) = q11EdgeS001G005082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P01LogK : Int := 2
def q11EdgeS001G005082P01LogDown : Rat := ((566293439681 : Rat) / 549755813888)
def q11EdgeS001G005082P01LogUp : Rat := ((1132586879363 : Rat) / 1099511627776)
def q11EdgeS001G005082P01LogY : Rat := ((16537625793 : Rat) / 1116049253569)
theorem q11EdgeS001G005082P01LogK_exact : logRed q11EdgeS001G005082P01LogArgument = q11EdgeS001G005082P01LogK := by
  have hBridge1 : q11EdgeS001G005082P01LogArgument = N3.frac (25814858904089542534158924094168170569846609) (6265245088842821810324207157176878506250000) := rfl
  have hInt2 : (6265245088842821810324207157176878506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2557236805682971042563645381303935639879711 : Int) * 25814858904089542534158924094168170569846609 + (10536652020303219804833185620234581994458237 : Int) * 6265245088842821810324207157176878506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P01LogArgument.num = (25814858904089542534158924094168170569846609 : Int) ∧ q11EdgeS001G005082P01LogArgument.den = (6265245088842821810324207157176878506250000 : Nat) := N3.canonical hInt2 (-2557236805682971042563645381303935639879711) (10536652020303219804833185620234581994458237) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25814858904089542534158924094168170569846609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25814858904089542534158924094168170569846609 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25814858904089542534158924094168170569846609 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6265245088842821810324207157176878506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6265245088842821810324207157176878506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6265245088842821810324207157176878506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25814858904089542534158924094168170569846609 : Int) * 1 * (25060980355371287241296828628707514025000000 : Int) = (25814858904089542534158924094168170569846609 : Int) * 6265245088842821810324207157176878506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P01LogArgument / pow2z (2 : Int)) = N3.frac (25814858904089542534158924094168170569846609) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25814858904089542534158924094168170569846609 : Int) * 3 ≤ (4 : Int) * 25060980355371287241296828628707514025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22799344709216521362710542232325544390460173 rfl
  have hBridge42 : (q11EdgeS001G005082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt45 : (2 : Int) * 25060980355371287241296828628707514025000000 ≤ (25814858904089542534158924094168170569846609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27322616001526053119883115025089483659539827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25814858904089542534158924094168170569846609 : Int) - (Nat.log2 6265245088842821810324207157176878506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G005082P01LogDown_exact : rdn (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK) = q11EdgeS001G005082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogArgument = N3.frac (25814858904089542534158924094168170569846609) (6265245088842821810324207157176878506250000) := rfl
  have hInt10 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25814858904089542534158924094168170569846609 : Int) * 1 * (25060980355371287241296828628707514025000000 : Int) = (25814858904089542534158924094168170569846609 : Int) * 6265245088842821810324207157176878506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK) = N3.frac (25814858904089542534158924094168170569846609) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25060980355371287241296828628707514025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132586879362 : Int) * 25060980355371287241296828628707514025000000 ≤ (25814858904089542534158924094168170569846609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908383514965683320526454924464512173811584 rfl
  have hInt18 : (25814858904089542534158924094168170569846609 : Int) * 1099511627776 < ((1132586879362 : Int)+1) * 25060980355371287241296828628707514025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24152596840405603920770373704243001851188415 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK)) = N3.frac (1132586879362) 1099511627776 := root129_rdn_cert (1132586879362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P01LogDown = N3.frac (566293439681) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132586879362 : Int) * 549755813888 = (566293439681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK)) = q11EdgeS001G005082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P01LogUp_exact : rup (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK) = q11EdgeS001G005082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogArgument = N3.frac (25814858904089542534158924094168170569846609) (6265245088842821810324207157176878506250000) := rfl
  have hInt10 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25814858904089542534158924094168170569846609 : Int) * 1 * (25060980355371287241296828628707514025000000 : Int) = (25814858904089542534158924094168170569846609 : Int) * 6265245088842821810324207157176878506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK) = N3.frac (25814858904089542534158924094168170569846609) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25060980355371287241296828628707514025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132586879363 : Int)-1) * 25060980355371287241296828628707514025000000 < (25814858904089542534158924094168170569846609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908383514965683320526454924464512173811583 rfl
  have hInt18 : (25814858904089542534158924094168170569846609 : Int) * 1099511627776 ≤ (1132586879363 : Int) * 25060980355371287241296828628707514025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24152596840405603920770373704243001851188416 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK)) = N3.frac (1132586879363) 1099511627776 := root129_rup_cert (1132586879363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P01LogUp = N3.frac (1132586879363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132586879363 : Int) * 1099511627776 = (1132586879363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P01LogArgument / pow2z q11EdgeS001G005082P01LogK)) = q11EdgeS001G005082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P01LogY_exact : logCoordinate q11EdgeS001G005082P01LogDown = q11EdgeS001G005082P01LogY := by
  have hBridge1 : q11EdgeS001G005082P01LogDown = N3.frac (566293439681) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566293439681 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16537625793 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P01LogDown - (1 : Rat)) = N3.frac (16537625793) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566293439681 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116049253569 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P01LogDown + (1 : Rat)) = N3.frac (1116049253569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16537625793 : Int) * 549755813888 * (1116049253569 : Int) = (16537625793 : Int) * 549755813888 * (1116049253569 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P01LogDown - (1 : Rat)) / (q11EdgeS001G005082P01LogDown + (1 : Rat))) = N3.frac (16537625793) (1116049253569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P01LogDown = ((q11EdgeS001G005082P01LogDown - (1 : Rat)) / (q11EdgeS001G005082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P01LogDown = N3.frac (16537625793) (1116049253569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt23 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16537625793 : Int) * 1116049253569 = (16537625793 : Int) * 1116049253569 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P01LogDown = q11EdgeS001G005082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P01LogH0 : Rat := ((1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852 : Rat) / 1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385)
def q11EdgeS001G005082P01LogH1 : Rat := ((926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249 : Rat) / 2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355)
def q11EdgeS001G005082P01LogH2 : Rat := ((148819216392510741300790777932863512028658487149058959811124180546907247712 : Rat) / 743979377722221497341145373438249513832516539822261540086825537964300701185)
def q11EdgeS001G005082P01LogH3 : Rat := ((17068694525698028109185369212530322856043104435255 : Rat) / 119460456646291193453070924222253446264517278570317)
def q11EdgeS001G005082P01LogH4 : Rat := ((13703686737912966341525012 : Rat) / 123311027702800283864538339)
def q11EdgeS001G005082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P01LogP1 : Rat := ((273493066869298878849 : Rat) / 1245565936391922059237761)
def q11EdgeS001G005082P01LogP2 : Rat := ((74798457625574788049231662836128379564801 : Rat) / 1551434501899885629260661353535759042396328293121)
def q11EdgeS001G005082P01LogP3 : Rat := ((20456859573111744149431124293728894416107551137378631843794049 : Rat) / 1932413968109666226860117853086362373590952051486393610615131267439742081)
def q11EdgeS001G005082P01LogP4 : Rat := ((5594809263164907159712952274214411376335628823792059916170646972183930494158169601 : Rat) / 2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641)
def q11EdgeS001G005082P01LogP5 : Rat := ((1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249 : Rat) / 2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801)
def q11EdgeS001G005082P01LogP6 : Rat := ((418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401 : Rat) / 3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561)
theorem q11EdgeS001G005082P01LogH6_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 6 0 = q11EdgeS001G005082P01LogH6 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P01LogH5_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 5 1 = q11EdgeS001G005082P01LogH5 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273493066869298878849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1245565936391922059237761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH6)) = q11EdgeS001G005082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 5 0 q11EdgeS001G005082P01LogH6 q11EdgeS001G005082P01LogH5 q11EdgeS001G005082P01LogH6_exact hBridge32
theorem q11EdgeS001G005082P01LogH4_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 4 2 = q11EdgeS001G005082P01LogH4 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH4 = N3.frac (13703686737912966341525012) (123311027702800283864538339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13701225300311142651615371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273493066869298878849 : Int) * (1 : Int) * (13701225300311142651615371 : Int) = (273493066869298878849 : Int) * 1245565936391922059237761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH5) = N3.frac (273493066869298878849) (13701225300311142651615371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13701225300311142651615371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123311027702800283864538339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13701225300311142651615371 + (273493066869298878849 : Int) * 9) * (123311027702800283864538339 : Int) = (13703686737912966341525012 : Int) * 9 * 13701225300311142651615371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH5)) = N3.frac (13703686737912966341525012) (123311027702800283864538339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123311027702800283864538339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123311027702800283864538339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13703686737912966341525012 : Int) * 123311027702800283864538339 = (13703686737912966341525012 : Int) * 123311027702800283864538339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH5)) = q11EdgeS001G005082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 4 1 q11EdgeS001G005082P01LogH5 q11EdgeS001G005082P01LogH4 q11EdgeS001G005082P01LogH5_exact hBridge32
theorem q11EdgeS001G005082P01LogH3_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 3 3 = q11EdgeS001G005082P01LogH3 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH3 = N3.frac (17068694525698028109185369212530322856043104435255) (119460456646291193453070924222253446264517278570317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P01LogH4 = N3.frac (13703686737912966341525012) (123311027702800283864538339) := rfl
  have hInt19 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123311027702800283864538339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17065779520898741921867274888893349466359611224331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273493066869298878849 : Int) * (13703686737912966341525012 : Int) * (17065779520898741921867274888893349466359611224331 : Int) = (416429257040883902584903376710484240499030132 : Int) * 1245565936391922059237761 * 123311027702800283864538339 := rfl
  have hBridge23 : ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH4) = N3.frac (416429257040883902584903376710484240499030132) (17065779520898741921867274888893349466359611224331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17065779520898741921867274888893349466359611224331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119460456646291193453070924222253446264517278570317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17065779520898741921867274888893349466359611224331 + (416429257040883902584903376710484240499030132 : Int) * 7) * (119460456646291193453070924222253446264517278570317 : Int) = (17068694525698028109185369212530322856043104435255 : Int) * 7 * 17065779520898741921867274888893349466359611224331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH4)) = N3.frac (17068694525698028109185369212530322856043104435255) (119460456646291193453070924222253446264517278570317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119460456646291193453070924222253446264517278570317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119460456646291193453070924222253446264517278570317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17068694525698028109185369212530322856043104435255 : Int) * 119460456646291193453070924222253446264517278570317 = (17068694525698028109185369212530322856043104435255 : Int) * 119460456646291193453070924222253446264517278570317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH4)) = q11EdgeS001G005082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 3 2 q11EdgeS001G005082P01LogH4 q11EdgeS001G005082P01LogH3 q11EdgeS001G005082P01LogH4_exact hBridge32
theorem q11EdgeS001G005082P01LogH2_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 2 4 = q11EdgeS001G005082P01LogH2 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH2 = N3.frac (148819216392510741300790777932863512028658487149058959811124180546907247712) (743979377722221497341145373438249513832516539822261540086825537964300701185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P01LogH3 = N3.frac (17068694525698028109185369212530322856043104435255) (119460456646291193453070924222253446264517278570317) := rfl
  have hInt19 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119460456646291193453070924222253446264517278570317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148795875544444299468229074687649902766503307964452308017365107592860140237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273493066869298878849 : Int) * (17068694525698028109185369212530322856043104435255 : Int) * (148795875544444299468229074687649902766503307964452308017365107592860140237 : Int) = (4668169613288366512340649042721852431035836921330358751814590809421495 : Int) * 1245565936391922059237761 * 119460456646291193453070924222253446264517278570317 := rfl
  have hBridge23 : ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH3) = N3.frac (4668169613288366512340649042721852431035836921330358751814590809421495) (148795875544444299468229074687649902766503307964452308017365107592860140237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148795875544444299468229074687649902766503307964452308017365107592860140237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (743979377722221497341145373438249513832516539822261540086825537964300701185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148795875544444299468229074687649902766503307964452308017365107592860140237 + (4668169613288366512340649042721852431035836921330358751814590809421495 : Int) * 5) * (743979377722221497341145373438249513832516539822261540086825537964300701185 : Int) = (148819216392510741300790777932863512028658487149058959811124180546907247712 : Int) * 5 * 148795875544444299468229074687649902766503307964452308017365107592860140237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH3)) = N3.frac (148819216392510741300790777932863512028658487149058959811124180546907247712) (743979377722221497341145373438249513832516539822261540086825537964300701185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (743979377722221497341145373438249513832516539822261540086825537964300701185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (743979377722221497341145373438249513832516539822261540086825537964300701185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148819216392510741300790777932863512028658487149058959811124180546907247712 : Int) * 743979377722221497341145373438249513832516539822261540086825537964300701185 = (148819216392510741300790777932863512028658487149058959811124180546907247712 : Int) * 743979377722221497341145373438249513832516539822261540086825537964300701185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH3)) = q11EdgeS001G005082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 2 3 q11EdgeS001G005082P01LogH3 q11EdgeS001G005082P01LogH2 q11EdgeS001G005082P01LogH3_exact hBridge32
theorem q11EdgeS001G005082P01LogH1_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 1 5 = q11EdgeS001G005082P01LogH1 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH1 = N3.frac (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249) (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P01LogH2 = N3.frac (148819216392510741300790777932863512028658487149058959811124180546907247712) (743979377722221497341145373438249513832516539822261540086825537964300701185) := rfl
  have hInt19 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (743979377722221497341145373438249513832516539822261540086825537964300701185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (926675370268858297082366308497300619503914135110236974912077574315228167102285960195499038929446785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273493066869298878849 : Int) * (148819216392510741300790777932863512028658487149058959811124180546907247712 : Int) * (926675370268858297082366308497300619503914135110236974912077574315228167102285960195499038929446785 : Int) = (40701023900273600037482407814351287198402470315971182369700561153719618942116691082433920443488 : Int) * 1245565936391922059237761 * 743979377722221497341145373438249513832516539822261540086825537964300701185 := rfl
  have hBridge23 : ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH2) = N3.frac (40701023900273600037482407814351287198402470315971182369700561153719618942116691082433920443488) (926675370268858297082366308497300619503914135110236974912077574315228167102285960195499038929446785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (926675370268858297082366308497300619503914135110236974912077574315228167102285960195499038929446785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 926675370268858297082366308497300619503914135110236974912077574315228167102285960195499038929446785 + (40701023900273600037482407814351287198402470315971182369700561153719618942116691082433920443488 : Int) * 3) * (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 : Int) = (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249 : Int) * 3 * 926675370268858297082366308497300619503914135110236974912077574315228167102285960195499038929446785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH2)) = N3.frac (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249) (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249 : Int) * 2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 = (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249 : Int) * 2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH2)) = q11EdgeS001G005082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 1 4 q11EdgeS001G005082P01LogH2 q11EdgeS001G005082P01LogH1 q11EdgeS001G005082P01LogH2_exact hBridge32
theorem q11EdgeS001G005082P01LogH0_exact : hsum (q11EdgeS001G005082P01LogY ^ 2) 0 6 = q11EdgeS001G005082P01LogH0 := by
  have hBridge1 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt2 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge6 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge8 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P01LogH0 = N3.frac (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852) (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P01LogH1 = N3.frac (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249) (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355) := rfl
  have hInt19 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273493066869298878849 : Int) * (926797473340559117882478755720743673365509342521184888459186675998689325959112310268746340690777249 : Int) * (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) = (84490894450208926599656183505324812105979569642303386379024042151280750759363554941154187874565550533106494916698835467 : Int) * 1245565936391922059237761 * 2780026110806574891247098925491901858511742405330710924736232722945684501306857880586497116788340355 := rfl
  have hBridge23 : ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH1) = N3.frac (84490894450208926599656183505324812105979569642303386379024042151280750759363554941154187874565550533106494916698835467) (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 + (84490894450208926599656183505324812105979569642303386379024042151280750759363554941154187874565550533106494916698835467 : Int) * 1) * (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) = (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852 : Int) * 1 * 1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH1)) = N3.frac (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852) (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852 : Int) * 1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 = (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852 : Int) * 1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P01LogY ^ 2) * q11EdgeS001G005082P01LogH1)) = q11EdgeS001G005082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 0 5 q11EdgeS001G005082P01LogH1 q11EdgeS001G005082P01LogH0 q11EdgeS001G005082P01LogH1_exact hBridge32
theorem q11EdgeS001G005082P01LogP0_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P01LogP0 := by
  have hBridge1 : q11EdgeS001G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P01LogP1_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P01LogP1 := by
  have hBridge1 : q11EdgeS001G005082P01LogP1 = N3.frac (273493066869298878849) (1245565936391922059237761) := rfl
  have hBridge2 : q11EdgeS001G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt4 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge8 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge10 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (273493066869298878849 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1 * 1245565936391922059237761 := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogP0 * (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273493066869298878849 : Int) * 1245565936391922059237761 = (273493066869298878849 : Int) * 1245565936391922059237761 := rfl
  have hBridge19 : (q11EdgeS001G005082P01LogP0 * (q11EdgeS001G005082P01LogY ^ 2)) = q11EdgeS001G005082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 0 q11EdgeS001G005082P01LogP0 q11EdgeS001G005082P01LogP1 q11EdgeS001G005082P01LogP0_exact hBridge19
theorem q11EdgeS001G005082P01LogP2_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P01LogP2 := by
  have hBridge1 : q11EdgeS001G005082P01LogP2 = N3.frac (74798457625574788049231662836128379564801) (1551434501899885629260661353535759042396328293121) := rfl
  have hBridge2 : q11EdgeS001G005082P01LogP1 = N3.frac (273493066869298878849) (1245565936391922059237761) := rfl
  have hBridge3 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt4 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge8 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge10 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge9.trans hBridge8
  have hInt11 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551434501899885629260661353535759042396328293121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273493066869298878849 : Int) * (273493066869298878849 : Int) * (1551434501899885629260661353535759042396328293121 : Int) = (74798457625574788049231662836128379564801 : Int) * 1245565936391922059237761 * 1245565936391922059237761 := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogP1 * (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (74798457625574788049231662836128379564801) (1551434501899885629260661353535759042396328293121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1551434501899885629260661353535759042396328293121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1551434501899885629260661353535759042396328293121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74798457625574788049231662836128379564801 : Int) * 1551434501899885629260661353535759042396328293121 = (74798457625574788049231662836128379564801 : Int) * 1551434501899885629260661353535759042396328293121 := rfl
  have hBridge19 : (q11EdgeS001G005082P01LogP1 * (q11EdgeS001G005082P01LogY ^ 2)) = q11EdgeS001G005082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 1 q11EdgeS001G005082P01LogP1 q11EdgeS001G005082P01LogP2 q11EdgeS001G005082P01LogP1_exact hBridge19
theorem q11EdgeS001G005082P01LogP3_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P01LogP3 := by
  have hBridge1 : q11EdgeS001G005082P01LogP3 = N3.frac (20456859573111744149431124293728894416107551137378631843794049) (1932413968109666226860117853086362373590952051486393610615131267439742081) := rfl
  have hBridge2 : q11EdgeS001G005082P01LogP2 = N3.frac (74798457625574788049231662836128379564801) (1551434501899885629260661353535759042396328293121) := rfl
  have hBridge3 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt4 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge8 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge10 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge9.trans hBridge8
  have hInt11 : (1551434501899885629260661353535759042396328293121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1932413968109666226860117853086362373590952051486393610615131267439742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74798457625574788049231662836128379564801 : Int) * (273493066869298878849 : Int) * (1932413968109666226860117853086362373590952051486393610615131267439742081 : Int) = (20456859573111744149431124293728894416107551137378631843794049 : Int) * 1551434501899885629260661353535759042396328293121 * 1245565936391922059237761 := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogP2 * (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (20456859573111744149431124293728894416107551137378631843794049) (1932413968109666226860117853086362373590952051486393610615131267439742081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1932413968109666226860117853086362373590952051486393610615131267439742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1932413968109666226860117853086362373590952051486393610615131267439742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20456859573111744149431124293728894416107551137378631843794049 : Int) * 1932413968109666226860117853086362373590952051486393610615131267439742081 = (20456859573111744149431124293728894416107551137378631843794049 : Int) * 1932413968109666226860117853086362373590952051486393610615131267439742081 := rfl
  have hBridge19 : (q11EdgeS001G005082P01LogP2 * (q11EdgeS001G005082P01LogY ^ 2)) = q11EdgeS001G005082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 2 q11EdgeS001G005082P01LogP2 q11EdgeS001G005082P01LogP3 q11EdgeS001G005082P01LogP2_exact hBridge19
theorem q11EdgeS001G005082P01LogP4_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P01LogP4 := by
  have hBridge1 : q11EdgeS001G005082P01LogP4 = N3.frac (5594809263164907159712952274214411376335628823792059916170646972183930494158169601) (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641) := rfl
  have hBridge2 : q11EdgeS001G005082P01LogP3 = N3.frac (20456859573111744149431124293728894416107551137378631843794049) (1932413968109666226860117853086362373590952051486393610615131267439742081) := rfl
  have hBridge3 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt4 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge8 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge10 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge9.trans hBridge8
  have hInt11 : (1932413968109666226860117853086362373590952051486393610615131267439742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20456859573111744149431124293728894416107551137378631843794049 : Int) * (273493066869298878849 : Int) * (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 : Int) = (5594809263164907159712952274214411376335628823792059916170646972183930494158169601 : Int) * 1932413968109666226860117853086362373590952051486393610615131267439742081 * 1245565936391922059237761 := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogP3 * (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (5594809263164907159712952274214411376335628823792059916170646972183930494158169601) (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5594809263164907159712952274214411376335628823792059916170646972183930494158169601 : Int) * 2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 = (5594809263164907159712952274214411376335628823792059916170646972183930494158169601 : Int) * 2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 := rfl
  have hBridge19 : (q11EdgeS001G005082P01LogP3 * (q11EdgeS001G005082P01LogY ^ 2)) = q11EdgeS001G005082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 3 q11EdgeS001G005082P01LogP3 q11EdgeS001G005082P01LogP4 q11EdgeS001G005082P01LogP3_exact hBridge19
theorem q11EdgeS001G005082P01LogP5_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P01LogP5 := by
  have hBridge1 : q11EdgeS001G005082P01LogP5 = N3.frac (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249) (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801) := rfl
  have hBridge2 : q11EdgeS001G005082P01LogP4 = N3.frac (5594809263164907159712952274214411376335628823792059916170646972183930494158169601) (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641) := rfl
  have hBridge3 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt4 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge8 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge10 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge9.trans hBridge8
  have hInt11 : (2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5594809263164907159712952274214411376335628823792059916170646972183930494158169601 : Int) * (273493066869298878849 : Int) * (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 : Int) = (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249 : Int) * 2406949013685346226187964437655326284425751000286329804966435257961631602863080416092205295920641 * 1245565936391922059237761 := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogP4 * (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249) (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249 : Int) * 2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 = (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249 : Int) * 2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 := rfl
  have hBridge19 : (q11EdgeS001G005082P01LogP4 * (q11EdgeS001G005082P01LogY ^ 2)) = q11EdgeS001G005082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 4 q11EdgeS001G005082P01LogP4 q11EdgeS001G005082P01LogP5 q11EdgeS001G005082P01LogP4_exact hBridge19
theorem q11EdgeS001G005082P01LogP6_exact : (q11EdgeS001G005082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P01LogP6 := by
  have hBridge1 : q11EdgeS001G005082P01LogP6 = N3.frac (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401) (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561) := rfl
  have hBridge2 : q11EdgeS001G005082P01LogP5 = N3.frac (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249) (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801) := rfl
  have hBridge3 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hInt4 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge8 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge10 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge9.trans hBridge8
  have hInt11 : (2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1530141543931732742558500584726214501337743593743897359385059481461576205060680160711326044223293669249 : Int) * (273493066869298878849 : Int) * (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 : Int) = (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401 : Int) * 2998013702078601495629738312261178476355491989544906648892594330960972912456476452474941415003312885123396744683206524801 * 1245565936391922059237761 := rfl
  have hBridge15 : (q11EdgeS001G005082P01LogP5 * (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401) (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401 : Int) * 3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 = (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401 : Int) * 3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 := rfl
  have hBridge19 : (q11EdgeS001G005082P01LogP5 * (q11EdgeS001G005082P01LogY ^ 2)) = q11EdgeS001G005082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01LogY ^ 2) 5 q11EdgeS001G005082P01LogP5 q11EdgeS001G005082P01LogP6 q11EdgeS001G005082P01LogP5_exact hBridge19
def q11EdgeS001G005082P01LogPositive : QI := ⟨((389208574275 : Rat) / 274877906944), ((778417148551 : Rat) / 549755813888)⟩
theorem q11EdgeS001G005082P01LogPositive_exact : logPos q11EdgeS001G005082P01LogArgument q11EdgeS001G005082P01LogK = q11EdgeS001G005082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P01LogArgument q11EdgeS001G005082P01LogK q11EdgeS001G005082P01LogDown q11EdgeS001G005082P01LogUp q11EdgeS001G005082P01LogY q11EdgeS001G005082P01LogH0 q11EdgeS001G005082P01LogP6 q11EdgeS001G005082P01LogPositive
    q11EdgeS001G005082P01LogDown_exact q11EdgeS001G005082P01LogUp_exact q11EdgeS001G005082P01LogY_exact q11EdgeS001G005082P01LogH0_exact q11EdgeS001G005082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01LogDown = N3.frac (566293439681) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082P01LogUp = N3.frac (1132586879363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P01LogY = N3.frac (16537625793) (1116049253569) := rfl
  have hBridge7 : q11EdgeS001G005082P01LogH0 = N3.frac (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852) (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385) := rfl
  have hBridge8 : q11EdgeS001G005082P01LogP6 = N3.frac (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401) (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566293439681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566293439680 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116049253569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116049253568 rfl
  have hInt15 : (0 : Int) * 1116049253569 ≤ (16537625793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16537625793 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G005082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16537625793 : Int) * (1154319766194711784744048906404059038208970395544431363210027841462125852046502797757793598964150026323040853197951210883852 : Int) * (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) = (19089708338791395071584247097801209630179441337329000389740307707212167323416346503645949988999825557641549364039164479868373162394636 : Int) * 1116049253569 * 1154235275300261575817449250220553713396864415974789059823648817419974571295743434202852444776275460772507746703034512048385 := rfl
  have hBridge21 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0) = N3.frac (19089708338791395071584247097801209630179441337329000389740307707212167323416346503645949988999825557641549364039164479868373162394636) (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19089708338791395071584247097801209630179441337329000389740307707212167323416346503645949988999825557641549364039164479868373162394636 : Int) * (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) = (38179416677582790143168494195602419260358882674658000779480615414424334646832693007291899977999651115283098728078328959736746324789272 : Int) * 1 * 1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) = N3.frac (38179416677582790143168494195602419260358882674658000779480615414424334646832693007291899977999651115283098728078328959736746324789272) (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4167577622313049972429073906444367736985170986309001280047683625977728881908906370142489035007084126479224670492594605785124118114829398836015254528218742209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16537625793 : Int) * (418483103594013611075046161779573680641529796607663024336525897126460472830415628129938684480013042800702307122235127814401 : Int) * (4167577622313049972429073906444367736985170986309001280047683625977728881908906370142489035007084126479224670492594605785124118114829398836015254528218742209 : Int) = (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * 1116049253569 * 3734223744145346121216723724174251956539790473779261156377732039034660194963801225005690799901324839948950565322085954675028316070866351802210561 := rfl
  have hBridge31 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) = N3.frac (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993) (4167577622313049972429073906444367736985170986309001280047683625977728881908906370142489035007084126479224670492594605785124118114829398836015254528218742209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116049253569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16537625793 : Int) * (16537625793 : Int) * (1245565936391922059237761 : Int) = (273493066869298878849 : Int) * 1116049253569 * 1116049253569 := rfl
  have hBridge36 : (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) = N3.frac (273493066869298878849) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G005082P01LogY ^ 2) = (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogY) := pow_two q11EdgeS001G005082P01LogY
  have hBridge38 : (q11EdgeS001G005082P01LogY ^ 2) = N3.frac (273493066869298878849) (1245565936391922059237761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1245565936391922059237761 - (273493066869298878849 : Int) * 1) * (1245565936391922059237761 : Int) = (1245292443325052760358912 : Int) * 1 * 1245565936391922059237761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2)) = N3.frac (1245292443325052760358912) (1245565936391922059237761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4167577622313049972429073906444367736985170986309001280047683625977728881908906370142489035007084126479224670492594605785124118114829398836015254528218742209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1245565936391922059237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4166662533394799712034880321810179595456822890490532325118436163554234071769463144693341328687366083777377167746729214667219022361238987380101301596300771328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245292443325052760358912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * 1245565936391922059237761 * (4166662533394799712034880321810179595456822890490532325118436163554234071769463144693341328687366083777377167746729214667219022361238987380101301596300771328 : Int) = (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * 4167577622313049972429073906444367736985170986309001280047683625977728881908906370142489035007084126479224670492594605785124118114829398836015254528218742209 * (1245292443325052760358912 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))) = N3.frac (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993) (4166662533394799712034880321810179595456822890490532325118436163554234071769463144693341328687366083777377167746729214667219022361238987380101301596300771328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4166662533394799712034880321810179595456822890490532325118436163554234071769463144693341328687366083777377167746729214667219022361238987380101301596300771328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * (2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 : Int) = (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * 1 * 4166662533394799712034880321810179595456822890490532325118436163554234071769463144693341328687366083777377167746729214667219022361238987380101301596300771328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2)))) = N3.frac (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993) (2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G005082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G005082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G005082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G005082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132586879363 : Int) * 549755813888 - (566293439681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G005082P01LogUp - q11EdgeS001G005082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132586879362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566293439681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1132586879362 : Int) = (1 : Int) * 1099511627776 * (566293439681 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G005082P01LogUp - q11EdgeS001G005082P01LogDown) / q11EdgeS001G005082P01LogDown) = N3.frac (1) (1132586879362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((38179416677582790143168494195602419260358882674658000779480615414424334646832693007291899977999651115283098728078328959736746324789272 : Int) * 2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 - (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * 1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065) * (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) = (23772269539576170426039325904265029093875461962094523504366120470714285038068876212334495485706053784287651756748831001107034698093635705427951864924382273727 : Int) * 1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 * 2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) = N3.frac (23772269539576170426039325904265029093875461962094523504366120470714285038068876212334495485706053784287651756748831001107034698093635705427951864924382273727) (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G005082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23772269539576170426039325904265029093875461962094523504366120470714285038068876212334495485706053784287651756748831001107034698093635705427951864924382273727 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640) * (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 : Int) = (108308293216324945451884034442985807934667746825153608018591320049632569939580973911000124769916236806392343237176813698674643872709683914229658270347859069393315667017297551 : Int) * 802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogK : Rat) * L2.lo)) = N3.frac (108308293216324945451884034442985807934667746825153608018591320049632569939580973911000124769916236806392343237176813698674643872709683914229658270347859069393315667017297551) (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((38179416677582790143168494195602419260358882674658000779480615414424334646832693007291899977999651115283098728078328959736746324789272 : Int) * 2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 + (6920716967931050494907753863711528481521307951356931932720117388331017298275257206671970343965152489597307432779283253554089694444993 : Int) * 1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065) * (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) = (23772269539576170426044654856330336002756540932569581381296891877836829875657070702723510369025725732336789173913684168524024624816875753533188513989104918337 : Int) * 1288183417441866154041515936714187680458441686913760449738410549455552184685575232889026135523209021195088810824191787878846216461936065 * 2083331266697399856017440160905089797728411445245266162559218081777117035884731572346670664343683041888688583873364607333609511180619493690050650798150385664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) = N3.frac (23772269539576170426044654856330336002756540932569581381296891877836829875657070702723510369025725732336789173913684168524024624816875753533188513989104918337) (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132586879362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23772269539576170426044654856330336002756540932569581381296891877836829875657070702723510369025725732336789173913684168524024624816875753533188513989104918337 : Int) * 1132586879362 + (1 : Int) * 802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640) * (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) = (23772269540284356749137433238770989977086171881276794863846353932749434683968493069295785270556087441055054338074334060147120245242016708402609599175399989057 : Int) * 802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 * 1132586879362 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogUp - q11EdgeS001G005082P01LogDown) / q11EdgeS001G005082P01LogDown)) = N3.frac (23772269540284356749137433238770989977086171881276794863846353932749434683968493069295785270556087441055054338074334060147120245242016708402609599175399989057) (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G005082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23772269540284356749137433238770989977086171881276794863846353932749434683968493069295785270556087441055054338074334060147120245242016708402609599175399989057 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640) * (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 : Int) = (108308293216392483362793903866839010637413579158058346492839358367777750125954705026334604092586341497656909562638214589148426961081997580632621628069196838469790715188777329 : Int) * 802082537678498944566714461948459572125438406419427472585298961484190058815621655353468205772317971127145104791245373823439661804538505070669500557287898480640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogUp - q11EdgeS001G005082P01LogDown) / q11EdgeS001G005082P01LogDown)) + ((q11EdgeS001G005082P01LogK : Rat) * L2.hi)) = N3.frac (108308293216392483362793903866839010637413579158058346492839358367777750125954705026334604092586341497656909562638214589148426961081997580632621628069196838469790715188777329) (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556834297100 : Int) * 76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 ≤ (108308293216324945451884034442985807934667746825153608018591320049632569939580973911000124769916236806392343237176813698674643872709683914229658270347859069393315667017297551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72380697623186361353210734682740132602597052309503159503298984710674971602182484503096984243084777460840556559019901058076918250094843931453133577954649815992025048548376576 rfl
  have hInt114 : (108308293216324945451884034442985807934667746825153608018591320049632569939580973911000124769916236806392343237176813698674643872709683914229658270347859069393315667017297551 : Int) * 1099511627776 < ((1556834297100 : Int)+1) * 76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4111853959006912626616618026883163384097131652310526160429630237997328623611511864688298442416127683578646702474294290990737485353850781249569951144614184007974951451623423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogK : Rat) * L2.lo))) = N3.frac (1556834297100) 1099511627776 := root129_rdn_cert (1556834297100 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556834297102 : Int)-1) * 76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 < (108308293216392483362793903866839010637413579158058346492839358367777750125954705026334604092586341497656909562638214589148426961081997580632621628069196838469790715188777329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70146864402094086817829567740069609767963394511724742598198793570606824684341842901732449302221120695201240639650841057992320192619033417021098734438862259263768135995490303 rfl
  have hInt118 : (108308293216392483362793903866839010637413579158058346492839358367777750125954705026334604092586341497656909562638214589148426961081997580632621628069196838469790715188777329 : Int) * 1099511627776 ≤ (1556834297102 : Int) * 76492551582193273979827352709623295986694183961813685663728614948672300225793996367785282685500905144419203261494195349067655735448694712702703529099264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6345687180099187161997784969553686218730789450088943065529821378065475541452153466052833383279784449217962621843354291075335542829661295681604794660401740736231864004509696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogUp - q11EdgeS001G005082P01LogDown) / q11EdgeS001G005082P01LogDown)) + ((q11EdgeS001G005082P01LogK : Rat) * L2.hi))) = N3.frac (1556834297102) 1099511627776 := root129_rup_cert (1556834297102 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G005082P01LogPositive.lo = N3.frac (389208574275) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G005082P01LogPositive.hi = N3.frac (778417148551) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556834297100 : Int) * 274877906944 = (389208574275 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogK : Rat) * L2.lo))) = q11EdgeS001G005082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556834297102 : Int) * 549755813888 = (778417148551 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P01LogY * q11EdgeS001G005082P01LogP6) / ((1 : Rat) - (q11EdgeS001G005082P01LogY ^ 2))))) + ((q11EdgeS001G005082P01LogUp - q11EdgeS001G005082P01LogDown) / q11EdgeS001G005082P01LogDown)) + ((q11EdgeS001G005082P01LogK : Rat) * L2.hi))) = q11EdgeS001G005082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G005082P01LogValue : QI := ⟨((389208574275 : Rat) / 274877906944), ((778417148551 : Rat) / 549755813888)⟩
theorem q11EdgeS001G005082P01LogValue_exact : logI q11EdgeS001G005082P01LogArgument = q11EdgeS001G005082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P01LogArgument q11EdgeS001G005082P01LogK q11EdgeS001G005082P01LogPositive q11EdgeS001G005082P01LogValue q11EdgeS001G005082P01LogK_exact q11EdgeS001G005082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01LogArgument = N3.frac (25814858904089542534158924094168170569846609) (6265245088842821810324207157176878506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6265245088842821810324207157176878506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6265245088842821810324207157176878506249999 rfl
  have hInt7 : (0 : Int) * 6265245088842821810324207157176878506250000 < (25814858904089542534158924094168170569846609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25814858904089542534158924094168170569846608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P01LogPositive.lo = N3.frac (389208574275) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G005082P01LogPositive.hi = N3.frac (778417148551) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G005082P01LogValue.lo = N3.frac (389208574275) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G005082P01LogValue.hi = N3.frac (778417148551) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389208574275 : Int) * 274877906944 = (389208574275 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G005082P01LogPositive.lo = q11EdgeS001G005082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778417148551 : Int) * 549755813888 = (778417148551 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G005082P01LogPositive.hi = q11EdgeS001G005082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P01AtanMagnitude : Rat := ((5076899631184152106103 : Rat) / 199872556825000000000)
def q11EdgeS001G005082P01AtanReduced : Rat := ((199872556825000000000 : Rat) / 5076899631184152106103)
def q11EdgeS001G005082P01AtanRatio : Rat := ((199872556825000000000 : Rat) / 5076899631184152106103)
def q11EdgeS001G005082P01AtanDown : Rat := ((43286693901 : Rat) / 1099511627776)
def q11EdgeS001G005082P01AtanUp : Rat := ((21643346951 : Rat) / 549755813888)
def q11EdgeS001G005082P01AtanIndex : Nat := 0
theorem q11EdgeS001G005082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P01AtanArgument = q11EdgeS001G005082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P01AtanArgument = N3.frac (5076899631184152106103) (199872556825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt5 : (0 : Int) * 199872556825000000000 ≤ (5076899631184152106103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076899631184152106103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P01AtanMagnitude = N3.frac (5076899631184152106103) (199872556825000000000) := rfl
  have hInt8 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076899631184152106103 : Int) * 199872556825000000000 = (5076899631184152106103 : Int) * 199872556825000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P01AtanArgument = q11EdgeS001G005082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P01AtanMagnitude = q11EdgeS001G005082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P01AtanMagnitude = N3.frac (5076899631184152106103) (199872556825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt5 : (1 : Int) * 199872556825000000000 < (5076899631184152106103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4877027074359152106102 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 199872556825000000000 * (5076899631184152106103 : Int) = (199872556825000000000 : Int) * 1 * (5076899631184152106103 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P01AtanMagnitude) = N3.frac (199872556825000000000) (5076899631184152106103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P01AtanReduced = N3.frac (199872556825000000000) (5076899631184152106103) := rfl
  have hInt14 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (199872556825000000000 : Int) * 5076899631184152106103 = (199872556825000000000 : Int) * 5076899631184152106103 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P01AtanMagnitude) = q11EdgeS001G005082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P01AtanIndex_exact : atIdx q11EdgeS001G005082P01AtanReduced = q11EdgeS001G005082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P01AtanReduced = N3.frac (199872556825000000000) (5076899631184152106103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5076899631184152106103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5076899631184152106102 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (199872556825000000000 : Int) * 8 < (1 : Int) * 5076899631184152106103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3477919176584152106102 rfl
  have hBridge13 : q11EdgeS001G005082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P01AtanIndex]
theorem q11EdgeS001G005082P01AtanRatio_exact : (q11EdgeS001G005082P01AtanReduced - (q11EdgeS001G005082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P01AtanReduced * ((q11EdgeS001G005082P01AtanIndex : Rat) / 4)) = q11EdgeS001G005082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P01AtanReduced = N3.frac (199872556825000000000) (5076899631184152106103) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((199872556825000000000 : Int) * 1 - (0 : Int) * 5076899631184152106103) * (5076899631184152106103 : Int) = (199872556825000000000 : Int) * 5076899631184152106103 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P01AtanReduced - ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (199872556825000000000) (5076899631184152106103) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199872556825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5076899631184152106103 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P01AtanReduced * ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P01AtanReduced * ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (199872556825000000000 : Int) * 1 * (5076899631184152106103 : Int) = (199872556825000000000 : Int) * 5076899631184152106103 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P01AtanReduced - ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P01AtanReduced * ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (199872556825000000000) (5076899631184152106103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P01AtanRatio = N3.frac (199872556825000000000) (5076899631184152106103) := rfl
  have hInt35 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5076899631184152106103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (199872556825000000000 : Int) * 5076899631184152106103 = (199872556825000000000 : Int) * 5076899631184152106103 := rfl
  have hBridge38 : ((q11EdgeS001G005082P01AtanReduced - ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P01AtanReduced * ((q11EdgeS001G005082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P01AtanDown_exact : rdn q11EdgeS001G005082P01AtanRatio = q11EdgeS001G005082P01AtanDown := by
  have hBridge1 : q11EdgeS001G005082P01AtanRatio = N3.frac (199872556825000000000) (5076899631184152106103) := rfl
  have hInt2 : 0 < (5076899631184152106103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43286693901 : Int) * 5076899631184152106103 ≤ (199872556825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238621992094965022197 rfl
  have hInt4 : (199872556825000000000 : Int) * 1099511627776 < ((43286693901 : Int)+1) * 5076899631184152106103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3838277639089187083905 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P01AtanRatio) = N3.frac (43286693901) 1099511627776 := root129_rdn_cert (43286693901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43286693901 : Int) * 1099511627776 = (43286693901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P01AtanRatio) = q11EdgeS001G005082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P01AtanUp_exact : rup q11EdgeS001G005082P01AtanRatio = q11EdgeS001G005082P01AtanUp := by
  have hBridge1 : q11EdgeS001G005082P01AtanRatio = N3.frac (199872556825000000000) (5076899631184152106103) := rfl
  have hInt2 : 0 < (5076899631184152106103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43286693902 : Int)-1) * 5076899631184152106103 < (199872556825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238621992094965022196 rfl
  have hInt4 : (199872556825000000000 : Int) * 1099511627776 ≤ (43286693902 : Int) * 5076899631184152106103 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3838277639089187083906 rfl
  have hBridge5 : (rup q11EdgeS001G005082P01AtanRatio) = N3.frac (43286693902) 1099511627776 := root129_rup_cert (43286693902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P01AtanUp = N3.frac (21643346951) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43286693902 : Int) * 549755813888 = (21643346951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P01AtanRatio) = q11EdgeS001G005082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P01AtanH0 : Rat := ((90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247 : Rat) / (35 * 2 ^ 400))
def q11EdgeS001G005082P01AtanH1 : Rat := ((74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539 : Rat) / (105 * 2 ^ 320))
def q11EdgeS001G005082P01AtanH2 : Rat := ((12354253583739235884294205630786473807875242277057981224381218912318252607 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G005082P01AtanH3 : Rat := ((1459742041466795075284351655150751131751133380165 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G005082P01AtanH4 : Rat := ((1207392761358273735126157 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G005082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P01AtanP1 : Rat := ((1873737868878870597801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G005082P01AtanP2 : Rat := ((3510893601270731665115475984215087106035601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G005082P01AtanP3 : Rat := ((6578494294305483999158075616233077483441209394483463726058313401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G005082P01AtanP4 : Rat := ((12326373879443767342357294752596050892437463261782944662487939192195537868122679431201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G005082P01AtanP5 : Rat := ((23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G005082P01AtanP6 : Rat := ((43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G005082P01AtanH6_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 6 0 = q11EdgeS001G005082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P01AtanH5_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 5 1 = q11EdgeS001G005082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1873737868878870597801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH6)) = q11EdgeS001G005082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P01AtanDown ^ 2) 5 0 q11EdgeS001G005082P01AtanH6 q11EdgeS001G005082P01AtanH5 q11EdgeS001G005082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fefbcf8d9b35bfe : q11EdgeS001G005082P01AtanH4 = N3.frac (1207392761358273735126157) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanH4_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 4 2 = q11EdgeS001G005082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH4 = N3.frac (1207392761358273735126157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fefbcf8d9b35bfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1873737868878870597801 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-170339806261715508891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH5) = N3.frac (-170339806261715508891) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-170339806261715508891 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207392761358273735126157 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH5)) = N3.frac (1207392761358273735126157) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207392761358273735126157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207392761358273735126157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH5)) = q11EdgeS001G005082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P01AtanDown ^ 2) 4 1 q11EdgeS001G005082P01AtanH5 q11EdgeS001G005082P01AtanH4 q11EdgeS001G005082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c84914ff2d41ced0 : q11EdgeS001G005082P01AtanH3 = N3.frac (1459742041466795075284351655150751131751133380165) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanH3_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 3 3 = q11EdgeS001G005082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH3 = N3.frac (1459742041466795075284351655150751131751133380165) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c84914ff2d41ced0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P01AtanH4 = N3.frac (1207392761358273735126157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fefbcf8d9b35bfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1873737868878870597801 : Int) * (1207392761358273735126157 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-251370837729691845619025366504555414971308973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH4) = N3.frac (-251370837729691845619025366504555414971308973) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-251370837729691845619025366504555414971308973 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1459742041466795075284351655150751131751133380165 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH4)) = N3.frac (1459742041466795075284351655150751131751133380165) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1459742041466795075284351655150751131751133380165 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1459742041466795075284351655150751131751133380165 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH4)) = q11EdgeS001G005082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P01AtanDown ^ 2) 3 2 q11EdgeS001G005082P01AtanH4 q11EdgeS001G005082P01AtanH3 q11EdgeS001G005082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3663adfc2e4632c9 : q11EdgeS001G005082P01AtanH2 = N3.frac (12354253583739235884294205630786473807875242277057981224381218912318252607) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanH2_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 2 4 = q11EdgeS001G005082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH2 = N3.frac (12354253583739235884294205630786473807875242277057981224381218912318252607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3663adfc2e4632c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P01AtanH3 = N3.frac (1459742041466795075284351655150751131751133380165) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c84914ff2d41ced0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1873737868878870597801 : Int) * (1459742041466795075284351655150751131751133380165 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-2735173941890884557775374882791160583429000214270296494004899346017165 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH3) = N3.frac (-2735173941890884557775374882791160583429000214270296494004899346017165) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-2735173941890884557775374882791160583429000214270296494004899346017165 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12354253583739235884294205630786473807875242277057981224381218912318252607 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH3)) = N3.frac (12354253583739235884294205630786473807875242277057981224381218912318252607) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12354253583739235884294205630786473807875242277057981224381218912318252607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12354253583739235884294205630786473807875242277057981224381218912318252607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH3)) = q11EdgeS001G005082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P01AtanDown ^ 2) 2 3 q11EdgeS001G005082P01AtanH3 q11EdgeS001G005082P01AtanH2 q11EdgeS001G005082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_520c294e837e027f : q11EdgeS001G005082P01AtanH1 = N3.frac (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanH1_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 1 5 = q11EdgeS001G005082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH1 = N3.frac (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_520c294e837e027f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P01AtanH2 = N3.frac (12354253583739235884294205630786473807875242277057981224381218912318252607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3663adfc2e4632c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1873737868878870597801 : Int) * (12354253583739235884294205630786473807875242277057981224381218912318252607 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-23148632781584705546312568397912041965695726599510230053421751170218637359111811547477816717207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH2) = N3.frac (-23148632781584705546312568397912041965695726599510230053421751170218637359111811547477816717207) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-23148632781584705546312568397912041965695726599510230053421751170218637359111811547477816717207 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH2)) = N3.frac (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH2)) = q11EdgeS001G005082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P01AtanDown ^ 2) 1 4 q11EdgeS001G005082P01AtanH2 q11EdgeS001G005082P01AtanH1 q11EdgeS001G005082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_850d7fa3144d647a : q11EdgeS001G005082P01AtanH0 = N3.frac (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanH0_exact : hsum (-q11EdgeS001G005082P01AtanDown ^ 2) 0 6 = q11EdgeS001G005082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge8 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (-1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P01AtanH0 = N3.frac (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_850d7fa3144d647a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P01AtanH1 = N3.frac (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_520c294e837e027f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1873737868878870597801 : Int) * (74690100358887098767186822010740587885197571102684316257986191020267034490245083816161239592628539 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-46649889824270026816321951122894851542901896984706629165428717107066388346273118952090149045013322069197828594621080913 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH1) = N3.frac (-46649889824270026816321951122894851542901896984706629165428717107066388346273118952090149045013322069197828594621080913) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-46649889824270026816321951122894851542901896984706629165428717107066388346273118952090149045013322069197828594621080913 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH1)) = N3.frac (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P01AtanDown ^ 2)) * q11EdgeS001G005082P01AtanH1)) = q11EdgeS001G005082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P01AtanDown ^ 2) 0 5 q11EdgeS001G005082P01AtanH1 q11EdgeS001G005082P01AtanH0 q11EdgeS001G005082P01AtanH1_exact hBridge33
theorem q11EdgeS001G005082P01AtanP0_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df0bea13e24688a6 : q11EdgeS001G005082P01AtanP1 = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanP1_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP1 = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df0bea13e24688a6
  have hBridge2 : q11EdgeS001G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge10 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1873737868878870597801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01AtanP0 * (q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1873737868878870597801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1873737868878870597801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P01AtanP0 * (q11EdgeS001G005082P01AtanDown ^ 2)) = q11EdgeS001G005082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01AtanDown ^ 2) 0 q11EdgeS001G005082P01AtanP0 q11EdgeS001G005082P01AtanP1 q11EdgeS001G005082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c13f515d0055d731 : q11EdgeS001G005082P01AtanP2 = N3.frac (3510893601270731665115475984215087106035601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanP2_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP2 = N3.frac (3510893601270731665115475984215087106035601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c13f515d0055d731
  have hBridge2 : q11EdgeS001G005082P01AtanP1 = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df0bea13e24688a6
  have hBridge3 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge10 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1873737868878870597801 : Int) * (1873737868878870597801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3510893601270731665115475984215087106035601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01AtanP1 * (q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (3510893601270731665115475984215087106035601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3510893601270731665115475984215087106035601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3510893601270731665115475984215087106035601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P01AtanP1 * (q11EdgeS001G005082P01AtanDown ^ 2)) = q11EdgeS001G005082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01AtanDown ^ 2) 1 q11EdgeS001G005082P01AtanP1 q11EdgeS001G005082P01AtanP2 q11EdgeS001G005082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04b82066481ff2a2 : q11EdgeS001G005082P01AtanP3 = N3.frac (6578494294305483999158075616233077483441209394483463726058313401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanP3_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP3 = N3.frac (6578494294305483999158075616233077483441209394483463726058313401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04b82066481ff2a2
  have hBridge2 : q11EdgeS001G005082P01AtanP2 = N3.frac (3510893601270731665115475984215087106035601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c13f515d0055d731
  have hBridge3 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge10 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3510893601270731665115475984215087106035601 : Int) * (1873737868878870597801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6578494294305483999158075616233077483441209394483463726058313401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01AtanP2 * (q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (6578494294305483999158075616233077483441209394483463726058313401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6578494294305483999158075616233077483441209394483463726058313401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6578494294305483999158075616233077483441209394483463726058313401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P01AtanP2 * (q11EdgeS001G005082P01AtanDown ^ 2)) = q11EdgeS001G005082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01AtanDown ^ 2) 2 q11EdgeS001G005082P01AtanP2 q11EdgeS001G005082P01AtanP3 q11EdgeS001G005082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74369844e51dc3d4 : q11EdgeS001G005082P01AtanP4 = N3.frac (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanP4_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP4 = N3.frac (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74369844e51dc3d4
  have hBridge2 : q11EdgeS001G005082P01AtanP3 = N3.frac (6578494294305483999158075616233077483441209394483463726058313401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04b82066481ff2a2
  have hBridge3 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge10 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6578494294305483999158075616233077483441209394483463726058313401 : Int) * (1873737868878870597801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01AtanP3 * (q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P01AtanP3 * (q11EdgeS001G005082P01AtanDown ^ 2)) = q11EdgeS001G005082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01AtanDown ^ 2) 3 q11EdgeS001G005082P01AtanP3 q11EdgeS001G005082P01AtanP4 q11EdgeS001G005082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d07bb4628c0ee98 : q11EdgeS001G005082P01AtanP5 = N3.frac (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanP5_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP5 = N3.frac (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d07bb4628c0ee98
  have hBridge2 : q11EdgeS001G005082P01AtanP4 = N3.frac (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74369844e51dc3d4
  have hBridge3 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge10 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12326373879443767342357294752596050892437463261782944662487939192195537868122679431201 : Int) * (1873737868878870597801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01AtanP4 * (q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P01AtanP4 * (q11EdgeS001G005082P01AtanDown ^ 2)) = q11EdgeS001G005082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01AtanDown ^ 2) 4 q11EdgeS001G005082P01AtanP4 q11EdgeS001G005082P01AtanP5 q11EdgeS001G005082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_187649aad0b3f159 : q11EdgeS001G005082P01AtanP6 = N3.frac (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanP6_exact : (q11EdgeS001G005082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P01AtanP6 = N3.frac (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_187649aad0b3f159
  have hBridge2 : q11EdgeS001G005082P01AtanP5 = N3.frac (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d07bb4628c0ee98
  have hBridge3 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43286693901 : Int) * (43286693901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873737868878870597801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P01AtanDown ^ 2) = (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanDown) := pow_two q11EdgeS001G005082P01AtanDown
  have hBridge10 : (q11EdgeS001G005082P01AtanDown ^ 2) = N3.frac (1873737868878870597801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23096393523873141226101958873518028532162521379969833497543282690324986661926883919707726792773509521389001 : Int) * (1873737868878870597801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P01AtanP5 * (q11EdgeS001G005082P01AtanDown ^ 2)) = N3.frac (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P01AtanP5 * (q11EdgeS001G005082P01AtanDown ^ 2)) = q11EdgeS001G005082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P01AtanDown ^ 2) 5 q11EdgeS001G005082P01AtanP5 q11EdgeS001G005082P01AtanP6 q11EdgeS001G005082P01AtanP5_exact hBridge19
def q11EdgeS001G005082P01AtanSeries : QI := ⟨((61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Rat) / (455 * 2 ^ 520)), ((61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G005082P01AtanShifted : QI := ⟨((61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Rat) / (455 * 2 ^ 520)), ((61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G005082P01AtanPositive : QI := ⟨((45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493 : Rat) / (8678436279296875 * 2 ^ 520)), ((45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G005082P01AtanValue : QI := ⟨((1683844475135 : Rat) / 1099511627776), ((1683844475137 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a4ef7a113c2f5422 : q11EdgeS001G005082P01AtanSeries.lo = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_570d78743c3fa92d : q11EdgeS001G005082P01AtanSeries.hi = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanSeries_exact : atser q11EdgeS001G005082P01AtanRatio = q11EdgeS001G005082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P01AtanRatio q11EdgeS001G005082P01AtanDown q11EdgeS001G005082P01AtanUp q11EdgeS001G005082P01AtanH0 q11EdgeS001G005082P01AtanP6 q11EdgeS001G005082P01AtanSeries
    q11EdgeS001G005082P01AtanDown_exact q11EdgeS001G005082P01AtanUp_exact q11EdgeS001G005082P01AtanH0_exact q11EdgeS001G005082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01AtanDown = N3.frac (43286693901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P01AtanUp = N3.frac (21643346951) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082P01AtanH0 = N3.frac (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_850d7fa3144d647a
  have hBridge7 : q11EdgeS001G005082P01AtanP6 = N3.frac (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_187649aad0b3f159
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43286693901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43286693901 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (43286693901 : Int) * (90332095843217530611140849068982520749996800852038116319907648761815600382243168693085497215759810778187413190451541187247 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (3910177782201151734521551394046287209224492465211429933124474984541333550752698638965898133200982682293079162386085679346055013880547 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanH0) = N3.frac (3910177782201151734521551394046287209224492465211429933124474984541333550752698638965898133200982682293079162386085679346055013880547) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43286693901 : Int) * (43276587180209807926832722964561279141563278524021743442503264779223144257965172834131671140884577469048765892249784704736186801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) = N3.frac (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) / (13 : Rat)) = N3.frac (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((3910177782201151734521551394046287209224492465211429933124474984541333550752698638965898133200982682293079162386085679346055013880547 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanH0) - ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) / (13 : Rat))) = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((3910177782201151734521551394046287209224492465211429933124474984541333550752698638965898133200982682293079162386085679346055013880547 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1873300382349682680686811483397297360957865684091336283863992815691386590069304217589618293805066151274435230819625578747066983012843400701 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (61452493442423724311735449054310163467593891059038944563757095269896276527809598166568995986756380338006320648156618043888644675625715930498158881333252082071 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanH0) + ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) / (13 : Rat))) = N3.frac (61452493442423724311735449054310163467593891059038944563757095269896276527809598166568995986756380338006320648156618043888644675625715930498158881333252082071) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21643346951 : Int) * 1099511627776 - (43286693901 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G005082P01AtanUp - q11EdgeS001G005082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((61452493442423724311735449054310163467593891059038944563757095269896276527809598166568995986756380338006320648156618043888644675625715930498158881333252082071 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanH0) + ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P01AtanUp - q11EdgeS001G005082P01AtanDown)) = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P01AtanSeries.lo = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4ef7a113c2f5422
  have hBridge52 : q11EdgeS001G005082P01AtanSeries.hi = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_570d78743c3fa92d
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanH0) - ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) / (13 : Rat))) = q11EdgeS001G005082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanH0) + ((q11EdgeS001G005082P01AtanDown * q11EdgeS001G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P01AtanUp - q11EdgeS001G005082P01AtanDown)) = q11EdgeS001G005082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9645d0c296faffa2 : q11EdgeS001G005082P01AtanShifted.lo = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61582f0cbece8464 : q11EdgeS001G005082P01AtanShifted.hi = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanShifted_exact : atanS q11EdgeS001G005082P01AtanReduced = q11EdgeS001G005082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P01AtanReduced q11EdgeS001G005082P01AtanRatio q11EdgeS001G005082P01AtanIndex q11EdgeS001G005082P01AtanSeries q11EdgeS001G005082P01AtanShifted
    q11EdgeS001G005082P01AtanIndex_exact q11EdgeS001G005082P01AtanRatio_exact q11EdgeS001G005082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01AtanSeries.lo = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4ef7a113c2f5422
  have hBridge5 : q11EdgeS001G005082P01AtanSeries.hi = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_570d78743c3fa92d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P01AtanSeries.lo) = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P01AtanSeries.hi) = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P01AtanShifted.lo = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9645d0c296faffa2
  have hBridge17 : q11EdgeS001G005082P01AtanShifted.hi = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61582f0cbece8464
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P01AtanSeries.lo) = q11EdgeS001G005082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P01AtanSeries.hi) = q11EdgeS001G005082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ce2861879626a6fb : q11EdgeS001G005082P01AtanPositive.lo = N3.frac (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5d7b9d43bf3d1a8 : q11EdgeS001G005082P01AtanPositive.hi = N3.frac (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P01AtanPositive_exact : atanP q11EdgeS001G005082P01AtanMagnitude = q11EdgeS001G005082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P01AtanMagnitude q11EdgeS001G005082P01AtanReduced q11EdgeS001G005082P01AtanShifted q11EdgeS001G005082P01AtanPositive
    q11EdgeS001G005082P01AtanReduced_exact q11EdgeS001G005082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01AtanMagnitude = N3.frac (5076899631184152106103) (199872556825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt7 : (1 : Int) * 199872556825000000000 < (5076899631184152106103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4877027074359152106102 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P01AtanShifted.lo = N3.frac (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9645d0c296faffa2
  have hBridge24 : q11EdgeS001G005082P01AtanShifted.hi = N3.frac (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61582f0cbece8464
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (61452493443844119902129225519588790207149781728154556718669657143537192944439142307731989343911119614900209495034339297548884689043144759432235051147614112151 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P01AtanShifted.hi) = N3.frac (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (61452493442423724180604422289832375819517087221228129296706497383502736657330101068171934681905085106733040081801987454678178518251925418203470070434214033001 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P01AtanShifted.lo) = N3.frac (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P01AtanPositive.lo = N3.frac (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce2861879626a6fb
  have hBridge46 : q11EdgeS001G005082P01AtanPositive.hi = N3.frac (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d7b9d43bf3d1a8
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P01AtanShifted.hi) = q11EdgeS001G005082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P01AtanShifted.lo) = q11EdgeS001G005082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P01AtanValue_exact : atanI q11EdgeS001G005082P01AtanArgument = q11EdgeS001G005082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P01AtanArgument q11EdgeS001G005082P01AtanMagnitude q11EdgeS001G005082P01AtanPositive q11EdgeS001G005082P01AtanValue
    q11EdgeS001G005082P01AtanMagnitude_exact q11EdgeS001G005082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01AtanArgument = N3.frac (5076899631184152106103) (199872556825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt7 : (0 : Int) * 199872556825000000000 ≤ (5076899631184152106103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076899631184152106103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P01AtanPositive.lo = N3.frac (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce2861879626a6fb
  have hBridge10 : q11EdgeS001G005082P01AtanPositive.hi = N3.frac (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d7b9d43bf3d1a8
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1683844475135 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 921768952536200355239306083436629852922637696056279916193426765086858006181621743953038874431419416267298102263900715252461462932250208828537711968830742627401502522605568 rfl
  have hInt13 : (45618539188208025617912092535016337364509763820133312708631013880357931108024732437979909907852783579363931916933704814098948760771273427164135784187484055258825944058687493 : Int) * 1099511627776 < ((1683844475135 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28866085579318690661880720157694522432248804922935609668104524684587959541100916705484718965734308413805770723296895930931415571635306867956751889094490857372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P01AtanPositive.lo) = N3.frac (1683844475135) 1099511627776 := root129_rdn_cert (1683844475135 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1683844475137 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 921771866313612888392867635135884753418645948170209608843041474512543838228448776310232322596729253366387796760097091000217249815343384793924647481227095210893466849509375 rfl
  have hInt17 : (45618539188235117516436062386856451632591898194101084471604935511483332913717314442992109501074846038688894170589801394588248167299727803713780087357937656361403209935097851 : Int) * 1099511627776 ≤ (1683844475137 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28866082665541278128727158605995267531752796670821679975454909975162273709054089673127525517568998576706681028800699555183659784752213691991364953582094504789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G005082P01AtanPositive.hi) = N3.frac (1683844475137) 1099511627776 := root129_rup_cert (1683844475137 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P01AtanValue.lo = N3.frac (1683844475135) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P01AtanValue.hi = N3.frac (1683844475137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683844475135 : Int) * 1099511627776 = (1683844475135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P01AtanPositive.lo) = q11EdgeS001G005082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683844475137 : Int) * 1099511627776 = (1683844475137 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P01AtanPositive.hi) = q11EdgeS001G005082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P01 : EV := ⟨⟨((-516814130757 : Rat) / 1099511627776), ((-258407065377 : Rat) / 549755813888)⟩, ⟨((389208574275 : Rat) / 549755813888), ((778417148551 : Rat) / 1099511627776)⟩, ⟨((1683844475135 : Rat) / 1099511627776), ((1683844475137 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P01AtU_exact : edge q11EdgeS001G005082P01U q11EdgeS001G005082Y = q11EdgeS001G005082P01 := by
  refine q11Edge082_exact q11EdgeS001G005082P01U q11EdgeS001G005082Y q11EdgeS001G005082P01LogArgument q11EdgeS001G005082P01AtanArgument q11EdgeS001G005082P01LogValue q11EdgeS001G005082P01AtanValue q11EdgeS001G005082P01
    q11EdgeS001G005082P01LogArgument_exact q11EdgeS001G005082P01AtanArgument_exact q11EdgeS001G005082P01LogValue_exact q11EdgeS001G005082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P01U = N3.frac (5076899631184152106103) (2503047160730860422500) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (2503047160730860422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503047160730860422499 rfl
  have hInt18 : (0 : Int) * 2503047160730860422500 ≤ (5076899631184152106103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076899631184152106103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P01LogValue.lo = N3.frac (389208574275) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G005082P01LogValue.hi = N3.frac (778417148551) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389208574275 : Int) * (549755813888 : Int) = (389208574275 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) = N3.frac (389208574275) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778417148551 : Int) * (1099511627776 : Int) = (778417148551 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) = N3.frac (778417148551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P01AtanValue.lo = N3.frac (1683844475135) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P01AtanValue.hi = N3.frac (1683844475137) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389208574275 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160547239613 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160547239613) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076899631184152106103 : Int) * (-160547239613 : Int) * (1376064729047641724490015047680000 : Int) = (-815082221578873395106756940658139 : Int) * 2503047160730860422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) - (1 : Rat))) = N3.frac (-815082221578873395106756940658139) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1683844475135 : Int) * (8600404556547760778062594048 : Int) = (1051732189190258084519921875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.lo) = N3.frac (1051732189190258084519921875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-815082221578873395106756940658139 : Int) * 8600404556547760778062594048 + (1051732189190258084519921875 : Int) * 1376064729047641724490015047680000) * (1376064729047641724490015047680000 : Int) = (-646805071308432101583569440658139 : Int) * 1376064729047641724490015047680000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.lo)) = N3.frac (-646805071308432101583569440658139) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778417148551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321094479225 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321094479225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110085178323811337959201203814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076899631184152106103 : Int) * (-321094479225 : Int) * (110085178323811337959201203814400 : Int) = (-65206577726106795623293189168407 : Int) * 2503047160730860422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) - (1 : Rat))) = N3.frac (-65206577726106795623293189168407) (110085178323811337959201203814400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1683844475137 : Int) * (8600404556547760778062594048 : Int) = (1051732189191507288000078125 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.hi) = N3.frac (1051732189191507288000078125) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110085178323811337959201203814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110085178323811337959201203814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65206577726106795623293189168407 : Int) * 8600404556547760778062594048 + (1051732189191507288000078125 : Int) * 110085178323811337959201203814400) * (110085178323811337959201203814400 : Int) = (-51744405704455502336892189168407 : Int) * 110085178323811337959201203814400 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.hi)) = N3.frac (-51744405704455502336892189168407) (110085178323811337959201203814400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376064729047641724490015047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-516814130757 : Int) * 1376064729047641724490015047680000 ≤ (-646805071308432101583569440658139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17752116548582998228860860891136 rfl
  have hInt80 : (-646805071308432101583569440658139 : Int) * 1099511627776 < ((-516814130757 : Int)+1) * 1376064729047641724490015047680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358312612499058726261154186788863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.lo))) = N3.frac (-516814130757) 1099511627776 := root129_rdn_cert (-516814130757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110085178323811337959201203814400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-516814130754 : Int)-1) * 110085178323811337959201203814400 < (-51744405704455502336892189168407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22115195802002953913429988999167 rfl
  have hInt84 : (-51744405704455502336892189168407 : Int) * 1099511627776 ≤ (-516814130754 : Int) * 110085178323811337959201203814400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87969982521808384045771214815232 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.hi))) = N3.frac (-516814130754) 1099511627776 := root129_rup_cert (-516814130754 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P01.g.lo = N3.frac (-516814130757) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-516814130757 : Int) * 1099511627776 = (-516814130757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.lo))) = q11EdgeS001G005082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P01.g.hi = N3.frac (-258407065377) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-516814130754 : Int) * 549755813888 = (-258407065377 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P01AtanValue.hi))) = q11EdgeS001G005082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P01.l.lo = N3.frac (389208574275) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389208574275 : Int) * 549755813888 = (389208574275 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.lo) = q11EdgeS001G005082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P01.l.hi = N3.frac (778417148551) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778417148551 : Int) * 1099511627776 = (778417148551 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P01LogValue.hi) = q11EdgeS001G005082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P01.a.lo = N3.frac (1683844475135) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1683844475135 : Int) * 1099511627776 = (1683844475135 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P01AtanValue.lo = q11EdgeS001G005082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P01.a.hi = N3.frac (1683844475137) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1683844475137 : Int) * 1099511627776 = (1683844475137 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P01AtanValue.hi = q11EdgeS001G005082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P01_exact : edge (q11EdgeS001G005082X - pinnedEdge 1) q11EdgeS001G005082Y = q11EdgeS001G005082P01 := by
  rw [q11EdgeS001G005082P01U_exact]
  exact q11EdgeS001G005082P01AtU_exact

end Li2Lean.P0.Q11Data
end
