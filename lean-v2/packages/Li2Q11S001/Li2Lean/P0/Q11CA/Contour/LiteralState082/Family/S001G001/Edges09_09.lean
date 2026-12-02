/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082F00U : Rat := ((581350928249697286509 : Rat) / 200202768009426205000)
def q11EdgeS001G001082F00LogArgument : Rat := ((338181568920431074852626795593957633407081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082F00AtanArgument : Rat := ((581350928249697286509 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082F00U_exact : q11EdgeS001G001082X + frequencyEdge 0 = q11EdgeS001G001082F00U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 2 + (1 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (581350928249697286509 : Int) * 200202768009426205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G001082X + frequencyEdge 0) = N3.frac (581350928249697286509) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082F00U = N3.frac (581350928249697286509) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581350928249697286509 : Int) * 200202768009426205000 = (581350928249697286509 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X + frequencyEdge 0) = q11EdgeS001G001082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082F00LogArgument_exact : q11EdgeS001G001082F00U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082F00LogArgument := by
  have hBridge1 : q11EdgeS001G001082F00U = N3.frac (581350928249697286509) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581350928249697286509 : Int) * (581350928249697286509 : Int) * (40081148318636128665559733340702025000000 : Int) = (337968901776784682524526795593957633407081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082F00U * q11EdgeS001G001082F00U) = N3.frac (337968901776784682524526795593957633407081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00U ^ 2) = (q11EdgeS001G001082F00U * q11EdgeS001G001082F00U) := pow_two q11EdgeS001G001082F00U
  have hBridge8 : (q11EdgeS001G001082F00U ^ 2) = N3.frac (337968901776784682524526795593957633407081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((337968901776784682524526795593957633407081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (338181568920431074852626795593957633407081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082F00U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (338181568920431074852626795593957633407081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082F00LogArgument = N3.frac (338181568920431074852626795593957633407081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338181568920431074852626795593957633407081 : Int) * 40081148318636128665559733340702025000000 = (338181568920431074852626795593957633407081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082F00U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082F00AtanArgument_exact : q11EdgeS001G001082F00U / q11EdgeS001G001082Y = q11EdgeS001G001082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G001082F00U = N3.frac (581350928249697286509) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581350928249697286509 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (581350928249697286509 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082F00U / q11EdgeS001G001082Y) = N3.frac (581350928249697286509) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082F00AtanArgument = N3.frac (581350928249697286509) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (581350928249697286509 : Int) * 14583111590000000000 = (581350928249697286509 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082F00U / q11EdgeS001G001082Y) = q11EdgeS001G001082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082F00LogK : Int := 3
def q11EdgeS001G001082F00LogDown : Rat := ((1159630471323 : Rat) / 1099511627776)
def q11EdgeS001G001082F00LogUp : Rat := ((289907617831 : Rat) / 274877906944)
def q11EdgeS001G001082F00LogY : Rat := ((60118843547 : Rat) / 2259142099099)
theorem q11EdgeS001G001082F00LogK_exact : logRed q11EdgeS001G001082F00LogArgument = q11EdgeS001G001082F00LogK := by
  have hBridge1 : q11EdgeS001G001082F00LogArgument = N3.frac (338181568920431074852626795593957633407081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16142766426785129903890891284403934967321 : Int) * 338181568920431074852626795593957633407081 + (-136203335132191145458783651981963597909265 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082F00LogArgument.num = (338181568920431074852626795593957633407081 : Int) ∧ q11EdgeS001G001082F00LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (16142766426785129903890891284403934967321) (-136203335132191145458783651981963597909265) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 338181568920431074852626795593957633407081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (338181568920431074852626795593957633407081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 338181568920431074852626795593957633407081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320649186549089029324477866725616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338181568920431074852626795593957633407081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (338181568920431074852626795593957633407081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082F00LogArgument / pow2z (3 : Int)) = N3.frac (338181568920431074852626795593957633407081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320649186549089029324477866725616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320649186549089029324477866725616199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (338181568920431074852626795593957633407081 : Int) * 3 ≤ (4 : Int) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268052039435062892740031080120591899778757 rfl
  have hBridge42 : (q11EdgeS001G001082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320649186549089029324477866725616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320649186549089029324477866725616199999999 rfl
  have hInt45 : (2 : Int) * 320649186549089029324477866725616200000000 ≤ (338181568920431074852626795593957633407081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373246333663115165908924653330640500221243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G001082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 338181568920431074852626795593957633407081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G001082F00LogDown_exact : rdn (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK) = q11EdgeS001G001082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogArgument = N3.frac (338181568920431074852626795593957633407081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320649186549089029324477866725616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338181568920431074852626795593957633407081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (338181568920431074852626795593957633407081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK) = N3.frac (338181568920431074852626795593957633407081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320649186549089029324477866725616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159630471323 : Int) * 320649186549089029324477866725616200000000 ≤ (338181568920431074852626795593957633407081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288039182992150441039289533796074554681856 rfl
  have hInt18 : (338181568920431074852626795593957633407081 : Int) * 1099511627776 < ((1159630471323 : Int)+1) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32610003556938588285188332929541645318143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK)) = N3.frac (1159630471323) 1099511627776 := root129_rdn_cert (1159630471323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F00LogDown = N3.frac (1159630471323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159630471323 : Int) * 1099511627776 = (1159630471323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK)) = q11EdgeS001G001082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F00LogUp_exact : rup (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK) = q11EdgeS001G001082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogArgument = N3.frac (338181568920431074852626795593957633407081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320649186549089029324477866725616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338181568920431074852626795593957633407081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (338181568920431074852626795593957633407081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK) = N3.frac (338181568920431074852626795593957633407081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320649186549089029324477866725616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159630471324 : Int)-1) * 320649186549089029324477866725616200000000 < (338181568920431074852626795593957633407081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288039182992150441039289533796074554681855 rfl
  have hInt18 : (338181568920431074852626795593957633407081 : Int) * 1099511627776 ≤ (1159630471324 : Int) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32610003556938588285188332929541645318144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK)) = N3.frac (1159630471324) 1099511627776 := root129_rup_cert (1159630471324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F00LogUp = N3.frac (289907617831) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159630471324 : Int) * 274877906944 = (289907617831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082F00LogArgument / pow2z q11EdgeS001G001082F00LogK)) = q11EdgeS001G001082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F00LogY_exact : logCoordinate q11EdgeS001G001082F00LogDown = q11EdgeS001G001082F00LogY := by
  have hBridge1 : q11EdgeS001G001082F00LogDown = N3.frac (1159630471323) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159630471323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60118843547 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082F00LogDown - (1 : Rat)) = N3.frac (60118843547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159630471323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259142099099 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082F00LogDown + (1 : Rat)) = N3.frac (2259142099099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60118843547 : Int) * 1099511627776 * (2259142099099 : Int) = (60118843547 : Int) * 1099511627776 * (2259142099099 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082F00LogDown - (1 : Rat)) / (q11EdgeS001G001082F00LogDown + (1 : Rat))) = N3.frac (60118843547) (2259142099099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082F00LogDown = ((q11EdgeS001G001082F00LogDown - (1 : Rat)) / (q11EdgeS001G001082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082F00LogDown = N3.frac (60118843547) (2259142099099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt23 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60118843547 : Int) * 2259142099099 = (60118843547 : Int) * 2259142099099 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082F00LogDown = q11EdgeS001G001082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082F00LogH0 : Rat := ((1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324 : Rat) / 1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495)
def q11EdgeS001G001082F00LogH1 : Rat := ((111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181 : Rat) / 335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495)
def q11EdgeS001G001082F00LogH2 : Rat := ((13167891285683171127913107876963619113998056481205029095422378116698408549024 : Rat) / 65806151241636166952935539334790262309384241207608304938082699999797079923495)
def q11EdgeS001G001082F00LogH3 : Rat := ((2580172066798114490119272248168320251300738607312895 : Rat) / 18051256172499695933398018905190279474721290317275493)
def q11EdgeS001G001082F00LogH4 : Rat := ((56173481741280653274600692 : Rat) / 505268579368222157724568299)
def q11EdgeS001G001082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F00LogP1 : Rat := ((3614275349428663541209 : Rat) / 5103723023921435936611801)
def q11EdgeS001G001082F00LogP2 : Rat := ((13062986301487687941197221145443840041181681 : Rat) / 26047988704905766137659478939668512950535772463601)
def q11EdgeS001G001082F00LogP3 : Rat := ((47213229379391258519634047951066742100018346176769956770399392329 : Rat) / 132941719680073064551384927949071236988655032742643040278954949494539555401)
def q11EdgeS001G001082F00LogP4 : Rat := ((170641611112854984391282226252390006275308381452148640735052032541845646286010849985761 : Rat) / 678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201)
def q11EdgeS001G001082F00LogP5 : Rat := ((616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049 : Rat) / 3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001)
def q11EdgeS001G001082F00LogP6 : Rat := ((2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241 : Rat) / 17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801)
theorem q11EdgeS001G001082F00LogH6_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 6 0 = q11EdgeS001G001082F00LogH6 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082F00LogH5_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 5 1 = q11EdgeS001G001082F00LogH5 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3614275349428663541209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5103723023921435936611801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH6)) = q11EdgeS001G001082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 5 0 q11EdgeS001G001082F00LogH6 q11EdgeS001G001082F00LogH5 q11EdgeS001G001082F00LogH6_exact hBridge32
theorem q11EdgeS001G001082F00LogH4_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 4 2 = q11EdgeS001G001082F00LogH4 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH4 = N3.frac (56173481741280653274600692) (505268579368222157724568299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56140953263135795302729811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3614275349428663541209 : Int) * (1 : Int) * (56140953263135795302729811 : Int) = (3614275349428663541209 : Int) * 5103723023921435936611801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH5) = N3.frac (3614275349428663541209) (56140953263135795302729811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56140953263135795302729811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505268579368222157724568299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56140953263135795302729811 + (3614275349428663541209 : Int) * 9) * (505268579368222157724568299 : Int) = (56173481741280653274600692 : Int) * 9 * 56140953263135795302729811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH5)) = N3.frac (56173481741280653274600692) (505268579368222157724568299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505268579368222157724568299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505268579368222157724568299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56173481741280653274600692 : Int) * 505268579368222157724568299 = (56173481741280653274600692 : Int) * 505268579368222157724568299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH5)) = q11EdgeS001G001082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 4 1 q11EdgeS001G001082F00LogH5 q11EdgeS001G001082F00LogH4 q11EdgeS001G001082F00LogH5_exact hBridge32
theorem q11EdgeS001G001082F00LogH3_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 3 3 = q11EdgeS001G001082F00LogH3 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH3 = N3.frac (2580172066798114490119272248168320251300738607312895) (18051256172499695933398018905190279474721290317275493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F00LogH4 = N3.frac (56173481741280653274600692) (505268579368222157724568299) := rfl
  have hInt19 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505268579368222157724568299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2578750881785670847628288415027182782103041473896499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3614275349428663541209 : Int) * (56173481741280653274600692 : Int) * (2578750881785670847628288415027182782103041473896499 : Int) = (203026430349091784426261877305352742528161916628 : Int) * 5103723023921435936611801 * 505268579368222157724568299 := rfl
  have hBridge23 : ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH4) = N3.frac (203026430349091784426261877305352742528161916628) (2578750881785670847628288415027182782103041473896499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2578750881785670847628288415027182782103041473896499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18051256172499695933398018905190279474721290317275493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2578750881785670847628288415027182782103041473896499 + (203026430349091784426261877305352742528161916628 : Int) * 7) * (18051256172499695933398018905190279474721290317275493 : Int) = (2580172066798114490119272248168320251300738607312895 : Int) * 7 * 2578750881785670847628288415027182782103041473896499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH4)) = N3.frac (2580172066798114490119272248168320251300738607312895) (18051256172499695933398018905190279474721290317275493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18051256172499695933398018905190279474721290317275493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18051256172499695933398018905190279474721290317275493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2580172066798114490119272248168320251300738607312895 : Int) * 18051256172499695933398018905190279474721290317275493 = (2580172066798114490119272248168320251300738607312895 : Int) * 18051256172499695933398018905190279474721290317275493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH4)) = q11EdgeS001G001082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 3 2 q11EdgeS001G001082F00LogH4 q11EdgeS001G001082F00LogH3 q11EdgeS001G001082F00LogH4_exact hBridge32
theorem q11EdgeS001G001082F00LogH2_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 2 4 = q11EdgeS001G001082F00LogH2 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH2 = N3.frac (13167891285683171127913107876963619113998056481205029095422378116698408549024) (65806151241636166952935539334790262309384241207608304938082699999797079923495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F00LogH3 = N3.frac (2580172066798114490119272248168320251300738607312895) (18051256172499695933398018905190279474721290317275493) := rfl
  have hInt19 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18051256172499695933398018905190279474721290317275493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13161230248327233390587107866958052461876848241521660987616539999959415984699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3614275349428663541209 : Int) * (2580172066798114490119272248168320251300738607312895 : Int) * (13161230248327233390587107866958052461876848241521660987616539999959415984699 : Int) = (1332207471187547465200002001113330424241647936673621561167623347798512865 : Int) * 5103723023921435936611801 * 18051256172499695933398018905190279474721290317275493 := rfl
  have hBridge23 : ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH3) = N3.frac (1332207471187547465200002001113330424241647936673621561167623347798512865) (13161230248327233390587107866958052461876848241521660987616539999959415984699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13161230248327233390587107866958052461876848241521660987616539999959415984699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65806151241636166952935539334790262309384241207608304938082699999797079923495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13161230248327233390587107866958052461876848241521660987616539999959415984699 + (1332207471187547465200002001113330424241647936673621561167623347798512865 : Int) * 5) * (65806151241636166952935539334790262309384241207608304938082699999797079923495 : Int) = (13167891285683171127913107876963619113998056481205029095422378116698408549024 : Int) * 5 * 13161230248327233390587107866958052461876848241521660987616539999959415984699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH3)) = N3.frac (13167891285683171127913107876963619113998056481205029095422378116698408549024) (65806151241636166952935539334790262309384241207608304938082699999797079923495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65806151241636166952935539334790262309384241207608304938082699999797079923495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65806151241636166952935539334790262309384241207608304938082699999797079923495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13167891285683171127913107876963619113998056481205029095422378116698408549024 : Int) * 65806151241636166952935539334790262309384241207608304938082699999797079923495 = (13167891285683171127913107876963619113998056481205029095422378116698408549024 : Int) * 65806151241636166952935539334790262309384241207608304938082699999797079923495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH3)) = q11EdgeS001G001082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 2 3 q11EdgeS001G001082F00LogH3 q11EdgeS001G001082F00LogH2 q11EdgeS001G001082F00LogH3_exact hBridge32
theorem q11EdgeS001G001082F00LogH1_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 1 5 = q11EdgeS001G001082F00LogH1 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH1 = N3.frac (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181) (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F00LogH2 = N3.frac (13167891285683171127913107876963619113998056481205029095422378116698408549024) (65806151241636166952935539334790262309384241207608304938082699999797079923495) := rfl
  have hInt19 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65806151241636166952935539334790262309384241207608304938082699999797079923495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3614275349428663541209 : Int) * (13167891285683171127913107876963619113998056481205029095422378116698408549024 : Int) * (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) = (47592384877801196940540951632195313062136453217796104427589811493763737861356429273455267320730016 : Int) * 5103723023921435936611801 * 65806151241636166952935539334790262309384241207608304938082699999797079923495 := rfl
  have hBridge23 : ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH2) = N3.frac (47592384877801196940540951632195313062136453217796104427589811493763737861356429273455267320730016) (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 + (47592384877801196940540951632195313062136453217796104427589811493763737861356429273455267320730016 : Int) * 3) * (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) = (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181 : Int) * 3 * 335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH2)) = N3.frac (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181) (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181 : Int) * 335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 = (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181 : Int) * 335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH2)) = q11EdgeS001G001082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 1 4 q11EdgeS001G001082F00LogH2 q11EdgeS001G001082F00LogH1 q11EdgeS001G001082F00LogH2_exact hBridge32
theorem q11EdgeS001G001082F00LogH0_exact : hsum (q11EdgeS001G001082F00LogY ^ 2) 0 6 = q11EdgeS001G001082F00LogH0 := by
  have hBridge1 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt2 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge6 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge8 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F00LogH0 = N3.frac (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324) (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F00LogH1 = N3.frac (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181) (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495) := rfl
  have hInt19 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3614275349428663541209 : Int) * (111999715454076032554048448398767475925463369593202074714568650612833122212146911835051214270852118181 : Int) * (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) = (404797810708691540672763412727115382800320790104370199160557260198829292336700645999528728873424385965241926018426031620829 : Int) * 5103723023921435936611801 * 335856369207594694071323722341405841837203699419952835830423182404018075422856666217333277010594164495 := rfl
  have hBridge23 : ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH1) = N3.frac (404797810708691540672763412727115382800320790104370199160557260198829292336700645999528728873424385965241926018426031620829) (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 + (404797810708691540672763412727115382800320790104370199160557260198829292336700645999528728873424385965241926018426031620829 : Int) * 1) * (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) = (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324 : Int) * 1 * 1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH1)) = N3.frac (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324) (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324 : Int) * 1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 = (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324 : Int) * 1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F00LogY ^ 2) * q11EdgeS001G001082F00LogH1)) = q11EdgeS001G001082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 0 5 q11EdgeS001G001082F00LogH1 q11EdgeS001G001082F00LogH0 q11EdgeS001G001082F00LogH1_exact hBridge32
theorem q11EdgeS001G001082F00LogP0_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F00LogP0 := by
  have hBridge1 : q11EdgeS001G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082F00LogP1_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F00LogP1 := by
  have hBridge1 : q11EdgeS001G001082F00LogP1 = N3.frac (3614275349428663541209) (5103723023921435936611801) := rfl
  have hBridge2 : q11EdgeS001G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt4 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge8 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge10 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3614275349428663541209 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 1 * 5103723023921435936611801 := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogP0 * (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3614275349428663541209 : Int) * 5103723023921435936611801 = (3614275349428663541209 : Int) * 5103723023921435936611801 := rfl
  have hBridge19 : (q11EdgeS001G001082F00LogP0 * (q11EdgeS001G001082F00LogY ^ 2)) = q11EdgeS001G001082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 0 q11EdgeS001G001082F00LogP0 q11EdgeS001G001082F00LogP1 q11EdgeS001G001082F00LogP0_exact hBridge19
theorem q11EdgeS001G001082F00LogP2_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F00LogP2 := by
  have hBridge1 : q11EdgeS001G001082F00LogP2 = N3.frac (13062986301487687941197221145443840041181681) (26047988704905766137659478939668512950535772463601) := rfl
  have hBridge2 : q11EdgeS001G001082F00LogP1 = N3.frac (3614275349428663541209) (5103723023921435936611801) := rfl
  have hBridge3 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt4 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge8 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge10 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge9.trans hBridge8
  have hInt11 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26047988704905766137659478939668512950535772463601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3614275349428663541209 : Int) * (3614275349428663541209 : Int) * (26047988704905766137659478939668512950535772463601 : Int) = (13062986301487687941197221145443840041181681 : Int) * 5103723023921435936611801 * 5103723023921435936611801 := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogP1 * (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (13062986301487687941197221145443840041181681) (26047988704905766137659478939668512950535772463601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26047988704905766137659478939668512950535772463601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26047988704905766137659478939668512950535772463601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13062986301487687941197221145443840041181681 : Int) * 26047988704905766137659478939668512950535772463601 = (13062986301487687941197221145443840041181681 : Int) * 26047988704905766137659478939668512950535772463601 := rfl
  have hBridge19 : (q11EdgeS001G001082F00LogP1 * (q11EdgeS001G001082F00LogY ^ 2)) = q11EdgeS001G001082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 1 q11EdgeS001G001082F00LogP1 q11EdgeS001G001082F00LogP2 q11EdgeS001G001082F00LogP1_exact hBridge19
theorem q11EdgeS001G001082F00LogP3_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F00LogP3 := by
  have hBridge1 : q11EdgeS001G001082F00LogP3 = N3.frac (47213229379391258519634047951066742100018346176769956770399392329) (132941719680073064551384927949071236988655032742643040278954949494539555401) := rfl
  have hBridge2 : q11EdgeS001G001082F00LogP2 = N3.frac (13062986301487687941197221145443840041181681) (26047988704905766137659478939668512950535772463601) := rfl
  have hBridge3 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt4 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge8 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge10 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge9.trans hBridge8
  have hInt11 : (26047988704905766137659478939668512950535772463601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132941719680073064551384927949071236988655032742643040278954949494539555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13062986301487687941197221145443840041181681 : Int) * (3614275349428663541209 : Int) * (132941719680073064551384927949071236988655032742643040278954949494539555401 : Int) = (47213229379391258519634047951066742100018346176769956770399392329 : Int) * 26047988704905766137659478939668512950535772463601 * 5103723023921435936611801 := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogP2 * (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (47213229379391258519634047951066742100018346176769956770399392329) (132941719680073064551384927949071236988655032742643040278954949494539555401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132941719680073064551384927949071236988655032742643040278954949494539555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132941719680073064551384927949071236988655032742643040278954949494539555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47213229379391258519634047951066742100018346176769956770399392329 : Int) * 132941719680073064551384927949071236988655032742643040278954949494539555401 = (47213229379391258519634047951066742100018346176769956770399392329 : Int) * 132941719680073064551384927949071236988655032742643040278954949494539555401 := rfl
  have hBridge19 : (q11EdgeS001G001082F00LogP2 * (q11EdgeS001G001082F00LogY ^ 2)) = q11EdgeS001G001082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 2 q11EdgeS001G001082F00LogP2 q11EdgeS001G001082F00LogP3 q11EdgeS001G001082F00LogP2_exact hBridge19
theorem q11EdgeS001G001082F00LogP4_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F00LogP4 := by
  have hBridge1 : q11EdgeS001G001082F00LogP4 = N3.frac (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761) (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201) := rfl
  have hBridge2 : q11EdgeS001G001082F00LogP3 = N3.frac (47213229379391258519634047951066742100018346176769956770399392329) (132941719680073064551384927949071236988655032742643040278954949494539555401) := rfl
  have hBridge3 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt4 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge8 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge10 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge9.trans hBridge8
  have hInt11 : (132941719680073064551384927949071236988655032742643040278954949494539555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47213229379391258519634047951066742100018346176769956770399392329 : Int) * (3614275349428663541209 : Int) * (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 : Int) = (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761 : Int) * 132941719680073064551384927949071236988655032742643040278954949494539555401 * 5103723023921435936611801 := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogP3 * (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761) (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761 : Int) * 678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 = (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761 : Int) * 678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 := rfl
  have hBridge19 : (q11EdgeS001G001082F00LogP3 * (q11EdgeS001G001082F00LogY ^ 2)) = q11EdgeS001G001082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 3 q11EdgeS001G001082F00LogP3 q11EdgeS001G001082F00LogP4 q11EdgeS001G001082F00LogP3_exact hBridge19
theorem q11EdgeS001G001082F00LogP5_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F00LogP5 := by
  have hBridge1 : q11EdgeS001G001082F00LogP5 = N3.frac (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049) (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001) := rfl
  have hBridge2 : q11EdgeS001G001082F00LogP4 = N3.frac (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761) (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201) := rfl
  have hBridge3 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt4 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge8 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge10 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge9.trans hBridge8
  have hInt11 : (678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170641611112854984391282226252390006275308381452148640735052032541845646286010849985761 : Int) * (3614275349428663541209 : Int) * (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 : Int) = (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049 : Int) * 678497715570898371861260045134153215832734746302935021879642792735390051359306396398653084869887201 * 5103723023921435936611801 := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogP4 * (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049) (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049 : Int) * 3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 = (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049 : Int) * 3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 := rfl
  have hBridge19 : (q11EdgeS001G001082F00LogP4 * (q11EdgeS001G001082F00LogY ^ 2)) = q11EdgeS001G001082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 4 q11EdgeS001G001082F00LogP4 q11EdgeS001G001082F00LogP5 q11EdgeS001G001082F00LogP4_exact hBridge19
theorem q11EdgeS001G001082F00LogP6_exact : (q11EdgeS001G001082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F00LogP6 := by
  have hBridge1 : q11EdgeS001G001082F00LogP6 = N3.frac (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241) (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801) := rfl
  have hBridge2 : q11EdgeS001G001082F00LogP5 = N3.frac (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049) (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001) := rfl
  have hBridge3 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hInt4 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge8 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge10 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge9.trans hBridge8
  have hInt11 : (3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616745768631984064394436585797107312388293035545325078264352011567661843336763078863713633098681377486725049 : Int) * (3614275349428663541209 : Int) * (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 : Int) = (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241 : Int) * 3462864412637291787297566350662044297885697912629719635639192078255358437398419973148624965928471214176192930244336995459001 * 5103723023921435936611801 := rfl
  have hBridge15 : (q11EdgeS001G001082F00LogP5 * (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241) (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241 : Int) * 17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 = (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241 : Int) * 17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 := rfl
  have hBridge19 : (q11EdgeS001G001082F00LogP5 * (q11EdgeS001G001082F00LogY ^ 2)) = q11EdgeS001G001082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00LogY ^ 2) 5 q11EdgeS001G001082F00LogP5 q11EdgeS001G001082F00LogP6 q11EdgeS001G001082F00LogP5_exact hBridge19
def q11EdgeS001G001082F00LogPositive : QI := ⟨((586225743321 : Rat) / 274877906944), ((1172451486643 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082F00LogPositive_exact : logPos q11EdgeS001G001082F00LogArgument q11EdgeS001G001082F00LogK = q11EdgeS001G001082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082F00LogArgument q11EdgeS001G001082F00LogK q11EdgeS001G001082F00LogDown q11EdgeS001G001082F00LogUp q11EdgeS001G001082F00LogY q11EdgeS001G001082F00LogH0 q11EdgeS001G001082F00LogP6 q11EdgeS001G001082F00LogPositive
    q11EdgeS001G001082F00LogDown_exact q11EdgeS001G001082F00LogUp_exact q11EdgeS001G001082F00LogY_exact q11EdgeS001G001082F00LogH0_exact q11EdgeS001G001082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00LogDown = N3.frac (1159630471323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F00LogUp = N3.frac (289907617831) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082F00LogY = N3.frac (60118843547) (2259142099099) := rfl
  have hBridge7 : q11EdgeS001G001082F00LogH0 = N3.frac (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324) (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495) := rfl
  have hBridge8 : q11EdgeS001G001082F00LogP6 = N3.frac (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241) (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159630471323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159630471322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259142099099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259142099098 rfl
  have hInt15 : (0 : Int) * 2259142099099 ≤ (60118843547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60118843547 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G001082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60118843547 : Int) * (1714522682066168126252968106990439042836220787541815589840560635996601255804554587354568886863466675403180742396965238783826324 : Int) * (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) = (103075120880918784284000332968538961841111188670975538165950187550246487321457742847190471524978696608612056198326462958042351326576131228 : Int) * 2259142099099 * 1714117884255459434712295343577711927453420466751711219641400078736402426512217886708569358134593251017215500470946812752205495 := rfl
  have hBridge21 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0) = N3.frac (103075120880918784284000332968538961841111188670975538165950187550246487321457742847190471524978696608612056198326462958042351326576131228) (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (103075120880918784284000332968538961841111188670975538165950187550246487321457742847190471524978696608612056198326462958042351326576131228 : Int) * (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) = (206150241761837568568000665937077923682222377341951076331900375100492974642915485694380943049957393217224112396652925916084702653152262456 : Int) * 1 * 3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) = N3.frac (206150241761837568568000665937077923682222377341951076331900375100492974642915485694380943049957393217224112396652925916084702653152262456) (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39926949766891820744220316816132172328897592665959144424905818964535136340823625905838413122692790998505503087997368036564517942704612153827472338117647630108299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60118843547 : Int) * (2229089028431013882109093645333184351698825409076803490413994339341435254646279158663428556824959812912205630363358748892464044241 : Int) * (39926949766891820744220316816132172328897592665959144424905818964535136340823625905838413122692790998505503087997368036564517942704612153827472338117647630108299 : Int) = (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * 2259142099099 * 17673500831495125956617525432793520488969930057308502819074895733438643543782325042230096099639817957569370721641357157995232235306630954218748270801 := rfl
  have hBridge31 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) = N3.frac (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827) (39926949766891820744220316816132172328897592665959144424905818964535136340823625905838413122692790998505503087997368036564517942704612153827472338117647630108299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259142099099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60118843547 : Int) * (60118843547 : Int) * (5103723023921435936611801 : Int) = (3614275349428663541209 : Int) * 2259142099099 * 2259142099099 := rfl
  have hBridge36 : (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) = N3.frac (3614275349428663541209) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G001082F00LogY ^ 2) = (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogY) := pow_two q11EdgeS001G001082F00LogY
  have hBridge38 : (q11EdgeS001G001082F00LogY ^ 2) = N3.frac (3614275349428663541209) (5103723023921435936611801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5103723023921435936611801 - (3614275349428663541209 : Int) * 1) * (5103723023921435936611801 : Int) = (5100108748572007273070592 : Int) * 1 * 5103723023921435936611801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2)) = N3.frac (5100108748572007273070592) (5103723023921435936611801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39926949766891820744220316816132172328897592665959144424905818964535136340823625905838413122692790998505503087997368036564517942704612153827472338117647630108299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5103723023921435936611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39898674919365029286687707080993955609006729846811927688728929253587205797558169459623623413428898035183573915067147897262529050721719226575227078261766889668608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5100108748572007273070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * 5103723023921435936611801 * (39898674919365029286687707080993955609006729846811927688728929253587205797558169459623623413428898035183573915067147897262529050721719226575227078261766889668608 : Int) = (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * 39926949766891820744220316816132172328897592665959144424905818964535136340823625905838413122692790998505503087997368036564517942704612153827472338117647630108299 * (5100108748572007273070592 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))) = N3.frac (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827) (39898674919365029286687707080993955609006729846811927688728929253587205797558169459623623413428898035183573915067147897262529050721719226575227078261766889668608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39898674919365029286687707080993955609006729846811927688728929253587205797558169459623623413428898035183573915067147897262529050721719226575227078261766889668608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * (19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 : Int) = (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * 1 * 39898674919365029286687707080993955609006729846811927688728929253587205797558169459623623413428898035183573915067147897262529050721719226575227078261766889668608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2)))) = N3.frac (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827) (19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G001082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G001082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G001082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G001082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((289907617831 : Int) * 1099511627776 - (1159630471323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G001082F00LogUp - q11EdgeS001G001082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159630471323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159630471323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159630471323 : Int) = (1 : Int) * 1099511627776 * (1159630471323 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G001082F00LogUp - q11EdgeS001G001082F00LogDown) / q11EdgeS001G001082F00LogDown) = N3.frac (1) (1159630471323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((206150241761837568568000665937077923682222377341951076331900375100492974642915485694380943049957393217224112396652925916084702653152262456 : Int) * 19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 - (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * 3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005) * (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 : Int) = (58410480640543452972726214341136020826560681570532332036669073050012040523256401551559893252414382380446278565270691465100208722346312214639588809439504293894179 : Int) * 3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 * 19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) = N3.frac (58410480640543452972726214341136020826560681570532332036669073050012040523256401551559893252414382380446278565270691465100208722346312214639588809439504293894179) (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G001082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((58410480640543452972726214341136020826560681570532332036669073050012040523256401551559893252414382380446278565270691465100208722346312214639588809439504293894179 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720) * (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 : Int) = (223159974859856271873096527095831497901160651279295508953060227586770222647231442169197865896534951923001756325768672579454042785326306865867073469881090034744453161789845332147 : Int) * 1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogK : Rat) * L2.lo)) = N3.frac (223159974859856271873096527095831497901160651279295508953060227586770222647231442169197865896534951923001756325768672579454042785326306865867073469881090034744453161789845332147) (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (121912617809170922820434660525259308805298341198592001271116172719294239936983295571072182652143855107505364740482951908302172099427475414535416072466509940654080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((206150241761837568568000665937077923682222377341951076331900375100492974642915485694380943049957393217224112396652925916084702653152262456 : Int) * 19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 + (134010254552578358461101703249757616727090308431956622747062439946211373088509761565373451038371758057031280738507277386099705403047565362827 : Int) * 3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005) * (121912617809170922820434660525259308805298341198592001271116172719294239936983295571072182652143855107505364740482951908302172099427475414535416072466509940654080 : Int) = (6490053404504828109718593593546626695253540992000629986294334108614141002825918882849238254683384016959706464387953872374849955953568080790061822641637387089461 : Int) * 3872435875140015350086578847634595532418649518804909222790942011919820053334409005948851151807416088069590842719974605625001223316102349005 * 19949337459682514643343853540496977804503364923405963844364464626793602898779084729811811706714449017591786957533573948631264525360859613287613539130883444834304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) = N3.frac (6490053404504828109718593593546626695253540992000629986294334108614141002825918882849238254683384016959706464387953872374849955953568080790061822641637387089461) (121912617809170922820434660525259308805298341198592001271116172719294239936983295571072182652143855107505364740482951908302172099427475414535416072466509940654080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (121912617809170922820434660525259308805298341198592001271116172719294239936983295571072182652143855107505364740482951908302172099427475414535416072466509940654080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159630471323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6490053404504828109718593593546626695253540992000629986294334108614141002825918882849238254683384016959706464387953872374849955953568080790061822641637387089461 : Int) * 1159630471323 + (1 : Int) * 121912617809170922820434660525259308805298341198592001271116172719294239936983295571072182652143855107505364740482951908302172099427475414535416072466509940654080) * (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 : Int) = (58410480641489628159141426201805711548680465466028115812364745835689665400827577888229527221617517352042003634483123962717059132022141336197285065629470884685789 : Int) * 121912617809170922820434660525259308805298341198592001271116172719294239936983295571072182652143855107505364740482951908302172099427475414535416072466509940654080 * 1159630471323 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogUp - q11EdgeS001G001082F00LogDown) / q11EdgeS001G001082F00LogDown)) = N3.frac (58410480641489628159141426201805711548680465466028115812364745835689665400827577888229527221617517352042003634483123962717059132022141336197285065629470884685789) (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G001082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((58410480641489628159141426201805711548680465466028115812364745835689665400827577888229527221617517352042003634483123962717059132022141336197285065629470884685789 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720) * (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 : Int) = (223159974859946506170820950746717776591333945320898386103923753740147718309147346500413779521060182707610089341288798596597244161065296583644502564469799715967756597492798267213 : Int) * 1097213560282538305383911944727333779247685070787328011440045554473648159432849660139649643869294695967548282664346567174719548894847278730818744652198589465886720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogUp - q11EdgeS001G001082F00LogDown) / q11EdgeS001G001082F00LogDown)) + ((q11EdgeS001G001082F00LogK : Rat) * L2.hi)) = N3.frac (223159974859946506170820950746717776591333945320898386103923753740147718309147346500413779521060182707610089341288798596597244161065296583644502564469799715967756597492798267213) (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344902973284 : Int) * 104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 ≤ (223159974859856271873096527095831497901160651279295508953060227586770222647231442169197865896534951923001756325768672579454042785326306865867073469881090034744453161789845332147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44721374099118335999032356841913422668689609608149806500000940042399446369558924487976970643200140934275379817441716268444463264047891532126890721596374858542726776223350915072 rfl
  have hInt114 : (223159974859856271873096527095831497901160651279295508953060227586770222647231442169197865896534951923001756325768672579454042785326306865867073469881090034744453161789845332147 : Int) * 1099511627776 < ((2344902973284 : Int)+1) * 104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59917065106293413400525895943514984928631430620439061778506822339502119128111216745433830659642447105842673872929469718524487855837293588533771419459551413457273223776649084927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogK : Rat) * L2.lo))) = N3.frac (2344902973284) 1099511627776 := root129_rdn_cert (2344902973284 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344902973286 : Int)-1) * 104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 < (223159974859946506170820950746717776591333945320898386103923753740147718309147346500413779521060182707610089341288798596597244161065296583644502564469799715967756597492798267213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39296594465911847656879131752104722278029889690473703148731273100032422910186621871318744507131433402573754524839556212014691647350615075120283413864872120269863220557840908287 rfl
  have hInt118 : (223159974859946506170820950746717776591333945320898386103923753740147718309147346500413779521060182707610089341288798596597244161065296583644502564469799715967756597492798267213 : Int) * 1099511627776 ≤ (2344902973286 : Int) * 104638439205411749399558252785428407597321040228588868278507762381901565497670141233410801302842588040118053690371185986968951119885185120660662141055926272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65341844739499901742679121033323685319291150538115165129776489281869142587483519362092056795711154637544299165531629774954259472534570045540378727191054151730136779442159091712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogUp - q11EdgeS001G001082F00LogDown) / q11EdgeS001G001082F00LogDown)) + ((q11EdgeS001G001082F00LogK : Rat) * L2.hi))) = N3.frac (2344902973286) 1099511627776 := root129_rup_cert (2344902973286 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G001082F00LogPositive.lo = N3.frac (586225743321) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G001082F00LogPositive.hi = N3.frac (1172451486643) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344902973284 : Int) * 274877906944 = (586225743321 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogK : Rat) * L2.lo))) = q11EdgeS001G001082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344902973286 : Int) * 549755813888 = (1172451486643 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F00LogY * q11EdgeS001G001082F00LogP6) / ((1 : Rat) - (q11EdgeS001G001082F00LogY ^ 2))))) + ((q11EdgeS001G001082F00LogUp - q11EdgeS001G001082F00LogDown) / q11EdgeS001G001082F00LogDown)) + ((q11EdgeS001G001082F00LogK : Rat) * L2.hi))) = q11EdgeS001G001082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G001082F00LogValue : QI := ⟨((586225743321 : Rat) / 274877906944), ((1172451486643 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082F00LogValue_exact : logI q11EdgeS001G001082F00LogArgument = q11EdgeS001G001082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082F00LogArgument q11EdgeS001G001082F00LogK q11EdgeS001G001082F00LogPositive q11EdgeS001G001082F00LogValue q11EdgeS001G001082F00LogK_exact q11EdgeS001G001082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00LogArgument = N3.frac (338181568920431074852626795593957633407081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (338181568920431074852626795593957633407081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338181568920431074852626795593957633407080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F00LogPositive.lo = N3.frac (586225743321) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G001082F00LogPositive.hi = N3.frac (1172451486643) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G001082F00LogValue.lo = N3.frac (586225743321) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G001082F00LogValue.hi = N3.frac (1172451486643) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586225743321 : Int) * 274877906944 = (586225743321 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G001082F00LogPositive.lo = q11EdgeS001G001082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172451486643 : Int) * 549755813888 = (1172451486643 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G001082F00LogPositive.hi = q11EdgeS001G001082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082F00AtanMagnitude : Rat := ((581350928249697286509 : Rat) / 14583111590000000000)
def q11EdgeS001G001082F00AtanReduced : Rat := ((14583111590000000000 : Rat) / 581350928249697286509)
def q11EdgeS001G001082F00AtanRatio : Rat := ((14583111590000000000 : Rat) / 581350928249697286509)
def q11EdgeS001G001082F00AtanDown : Rat := ((27581104601 : Rat) / 1099511627776)
def q11EdgeS001G001082F00AtanUp : Rat := ((13790552301 : Rat) / 549755813888)
def q11EdgeS001G001082F00AtanIndex : Nat := 0
theorem q11EdgeS001G001082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082F00AtanArgument = q11EdgeS001G001082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082F00AtanArgument = N3.frac (581350928249697286509) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (581350928249697286509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581350928249697286509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082F00AtanMagnitude = N3.frac (581350928249697286509) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581350928249697286509 : Int) * 14583111590000000000 = (581350928249697286509 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082F00AtanArgument = q11EdgeS001G001082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082F00AtanMagnitude = q11EdgeS001G001082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G001082F00AtanMagnitude = N3.frac (581350928249697286509) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (581350928249697286509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566767816659697286508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (581350928249697286509 : Int) = (14583111590000000000 : Int) * 1 * (581350928249697286509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082F00AtanMagnitude) = N3.frac (14583111590000000000) (581350928249697286509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082F00AtanReduced = N3.frac (14583111590000000000) (581350928249697286509) := rfl
  have hInt14 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 581350928249697286509 = (14583111590000000000 : Int) * 581350928249697286509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082F00AtanMagnitude) = q11EdgeS001G001082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082F00AtanIndex_exact : atIdx q11EdgeS001G001082F00AtanReduced = q11EdgeS001G001082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G001082F00AtanReduced = N3.frac (14583111590000000000) (581350928249697286509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (581350928249697286509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581350928249697286508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 581350928249697286509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464686035529697286508 rfl
  have hBridge13 : q11EdgeS001G001082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082F00AtanIndex]
theorem q11EdgeS001G001082F00AtanRatio_exact : (q11EdgeS001G001082F00AtanReduced - (q11EdgeS001G001082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082F00AtanReduced * ((q11EdgeS001G001082F00AtanIndex : Rat) / 4)) = q11EdgeS001G001082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G001082F00AtanReduced = N3.frac (14583111590000000000) (581350928249697286509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 581350928249697286509) * (581350928249697286509 : Int) = (14583111590000000000 : Int) * 581350928249697286509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082F00AtanReduced - ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (581350928249697286509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 581350928249697286509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082F00AtanReduced * ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082F00AtanReduced * ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (581350928249697286509 : Int) = (14583111590000000000 : Int) * 581350928249697286509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F00AtanReduced - ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F00AtanReduced * ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (581350928249697286509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082F00AtanRatio = N3.frac (14583111590000000000) (581350928249697286509) := rfl
  have hInt35 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (581350928249697286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 581350928249697286509 = (14583111590000000000 : Int) * 581350928249697286509 := rfl
  have hBridge38 : ((q11EdgeS001G001082F00AtanReduced - ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F00AtanReduced * ((q11EdgeS001G001082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082F00AtanDown_exact : rdn q11EdgeS001G001082F00AtanRatio = q11EdgeS001G001082F00AtanDown := by
  have hBridge1 : q11EdgeS001G001082F00AtanRatio = N3.frac (14583111590000000000) (581350928249697286509) := rfl
  have hInt2 : 0 < (581350928249697286509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27581104601 : Int) * 581350928249697286509 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416604818049404872091 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((27581104601 : Int)+1) * 581350928249697286509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164746110200292414417 rfl
  have hBridge5 : (rdn q11EdgeS001G001082F00AtanRatio) = N3.frac (27581104601) 1099511627776 := root129_rdn_cert (27581104601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27581104601 : Int) * 1099511627776 = (27581104601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082F00AtanRatio) = q11EdgeS001G001082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082F00AtanUp_exact : rup q11EdgeS001G001082F00AtanRatio = q11EdgeS001G001082F00AtanUp := by
  have hBridge1 : q11EdgeS001G001082F00AtanRatio = N3.frac (14583111590000000000) (581350928249697286509) := rfl
  have hInt2 : 0 < (581350928249697286509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27581104602 : Int)-1) * 581350928249697286509 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416604818049404872090 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (27581104602 : Int) * 581350928249697286509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164746110200292414418 rfl
  have hBridge5 : (rup q11EdgeS001G001082F00AtanRatio) = N3.frac (27581104602) 1099511627776 := root129_rup_cert (27581104602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F00AtanUp = N3.frac (13790552301) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27581104602 : Int) * 549755813888 = (13790552301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082F00AtanRatio) = q11EdgeS001G001082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082F00AtanH0 : Rat := ((8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082F00AtanH1 : Rat := ((2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082F00AtanH2 : Rat := ((1223874949232278564520487664447677277722029802320666183650152612911918395093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082F00AtanH3 : Rat := ((144617885439921056294832020107421948365938828419935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082F00AtanH4 : Rat := ((13291337559781819191445127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F00AtanP1 : Rat := ((760717331011303369201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082F00AtanP2 : Rat := ((578690857700960898699912411217294115378401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082F00AtanP3 : Rat := ((440220164750916927412196054485464311383014472990057758324027601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082F00AtanP4 : Rat := ((334883108786673775875631179650733558765084403826839766956630375047703845963417316801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082F00AtanP5 : Rat := ((254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082F00AtanP6 : Rat := ((193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082F00AtanH6_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 6 0 = q11EdgeS001G001082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082F00AtanH5_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 5 1 = q11EdgeS001G001082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-760717331011303369201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH6)) = q11EdgeS001G001082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F00AtanDown ^ 2) 5 0 q11EdgeS001G001082F00AtanH6 q11EdgeS001G001082F00AtanH5 q11EdgeS001G001082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd7035d8c3c46d80 : q11EdgeS001G001082F00AtanH4 = N3.frac (13291337559781819191445127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanH4_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 4 2 = q11EdgeS001G001082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH4 = N3.frac (13291337559781819191445127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd7035d8c3c46d80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-760717331011303369201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-760717331011303369201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH5) = N3.frac (-760717331011303369201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-760717331011303369201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291337559781819191445127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH5)) = N3.frac (13291337559781819191445127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291337559781819191445127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291337559781819191445127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH5)) = q11EdgeS001G001082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F00AtanDown ^ 2) 4 1 q11EdgeS001G001082F00AtanH5 q11EdgeS001G001082F00AtanH4 q11EdgeS001G001082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b409cf40a508e954 : q11EdgeS001G001082F00AtanH3 = N3.frac (144617885439921056294832020107421948365938828419935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanH3_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 3 3 = q11EdgeS001G001082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH3 = N3.frac (144617885439921056294832020107421948365938828419935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b409cf40a508e954
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F00AtanH4 = N3.frac (13291337559781819191445127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd7035d8c3c46d80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-760717331011303369201 : Int) * (13291337559781819191445127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10110950834047515333254047355724368571213333527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH4) = N3.frac (-10110950834047515333254047355724368571213333527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10110950834047515333254047355724368571213333527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144617885439921056294832020107421948365938828419935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH4)) = N3.frac (144617885439921056294832020107421948365938828419935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144617885439921056294832020107421948365938828419935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144617885439921056294832020107421948365938828419935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH4)) = q11EdgeS001G001082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F00AtanDown ^ 2) 3 2 q11EdgeS001G001082F00AtanH4 q11EdgeS001G001082F00AtanH3 q11EdgeS001G001082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09d3a4a1d09dd4d1 : q11EdgeS001G001082F00AtanH2 = N3.frac (1223874949232278564520487664447677277722029802320666183650152612911918395093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanH2_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 2 4 = q11EdgeS001G001082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH2 = N3.frac (1223874949232278564520487664447677277722029802320666183650152612911918395093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09d3a4a1d09dd4d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F00AtanH3 = N3.frac (144617885439921056294832020107421948365938828419935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b409cf40a508e954
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-760717331011303369201 : Int) * (144617885439921056294832020107421948365938828419935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-110013331828355176147500713433050749283307642827550865624096916773421935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH3) = N3.frac (-110013331828355176147500713433050749283307642827550865624096916773421935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-110013331828355176147500713433050749283307642827550865624096916773421935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223874949232278564520487664447677277722029802320666183650152612911918395093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH3)) = N3.frac (1223874949232278564520487664447677277722029802320666183650152612911918395093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223874949232278564520487664447677277722029802320666183650152612911918395093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223874949232278564520487664447677277722029802320666183650152612911918395093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH3)) = q11EdgeS001G001082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F00AtanDown ^ 2) 2 3 q11EdgeS001G001082F00AtanH3 q11EdgeS001G001082F00AtanH2 q11EdgeS001G001082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e704eb0515cc1a06 : q11EdgeS001G001082F00AtanH1 = N3.frac (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanH1_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 1 5 = q11EdgeS001G001082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH1 = N3.frac (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e704eb0515cc1a06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F00AtanH2 = N3.frac (1223874949232278564520487664447677277722029802320666183650152612911918395093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09d3a4a1d09dd4d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-760717331011303369201 : Int) * (1223874949232278564520487664447677277722029802320666183650152612911918395093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-931022884871573359057564247038314019457866569140825500475055469903104044408688710095919565730693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH2) = N3.frac (-931022884871573359057564247038314019457866569140825500475055469903104044408688710095919565730693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-931022884871573359057564247038314019457866569140825500475055469903104044408688710095919565730693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH2)) = N3.frac (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH2)) = q11EdgeS001G001082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F00AtanDown ^ 2) 1 4 q11EdgeS001G001082F00AtanH2 q11EdgeS001G001082F00AtanH1 q11EdgeS001G001082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a15e380b0fb18adc : q11EdgeS001G001082F00AtanH0 = N3.frac (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanH0_exact : hsum (-q11EdgeS001G001082F00AtanDown ^ 2) 0 6 = q11EdgeS001G001082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge8 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (-760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F00AtanH0 = N3.frac (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a15e380b0fb18adc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F00AtanH1 = N3.frac (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e704eb0515cc1a06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-760717331011303369201 : Int) * (2466134003603779571807192506378794378346665856752793123788358001564760679232231146566425290846014587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1876030877137687200519364115074835322180559903713528756069690107488992473836539032659650303331890797142923605516292534987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH1) = N3.frac (-1876030877137687200519364115074835322180559903713528756069690107488992473836539032659650303331890797142923605516292534987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1876030877137687200519364115074835322180559903713528756069690107488992473836539032659650303331890797142923605516292534987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH1)) = N3.frac (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F00AtanDown ^ 2)) * q11EdgeS001G001082F00AtanH1)) = q11EdgeS001G001082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F00AtanDown ^ 2) 0 5 q11EdgeS001G001082F00AtanH1 q11EdgeS001G001082F00AtanH0 q11EdgeS001G001082F00AtanH1_exact hBridge33
theorem q11EdgeS001G001082F00AtanP0_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df9676bac63c182f : q11EdgeS001G001082F00AtanP1 = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanP1_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP1 = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df9676bac63c182f
  have hBridge2 : q11EdgeS001G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge10 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (760717331011303369201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00AtanP0 * (q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760717331011303369201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (760717331011303369201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F00AtanP0 * (q11EdgeS001G001082F00AtanDown ^ 2)) = q11EdgeS001G001082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00AtanDown ^ 2) 0 q11EdgeS001G001082F00AtanP0 q11EdgeS001G001082F00AtanP1 q11EdgeS001G001082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f95927b1662df2e : q11EdgeS001G001082F00AtanP2 = N3.frac (578690857700960898699912411217294115378401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanP2_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP2 = N3.frac (578690857700960898699912411217294115378401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f95927b1662df2e
  have hBridge2 : q11EdgeS001G001082F00AtanP1 = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df9676bac63c182f
  have hBridge3 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge10 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (760717331011303369201 : Int) * (760717331011303369201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (578690857700960898699912411217294115378401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00AtanP1 * (q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (578690857700960898699912411217294115378401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (578690857700960898699912411217294115378401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (578690857700960898699912411217294115378401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F00AtanP1 * (q11EdgeS001G001082F00AtanDown ^ 2)) = q11EdgeS001G001082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00AtanDown ^ 2) 1 q11EdgeS001G001082F00AtanP1 q11EdgeS001G001082F00AtanP2 q11EdgeS001G001082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b17a48aa24b643b8 : q11EdgeS001G001082F00AtanP3 = N3.frac (440220164750916927412196054485464311383014472990057758324027601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanP3_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP3 = N3.frac (440220164750916927412196054485464311383014472990057758324027601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b17a48aa24b643b8
  have hBridge2 : q11EdgeS001G001082F00AtanP2 = N3.frac (578690857700960898699912411217294115378401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f95927b1662df2e
  have hBridge3 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge10 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (578690857700960898699912411217294115378401 : Int) * (760717331011303369201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (440220164750916927412196054485464311383014472990057758324027601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00AtanP2 * (q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (440220164750916927412196054485464311383014472990057758324027601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (440220164750916927412196054485464311383014472990057758324027601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (440220164750916927412196054485464311383014472990057758324027601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F00AtanP2 * (q11EdgeS001G001082F00AtanDown ^ 2)) = q11EdgeS001G001082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00AtanDown ^ 2) 2 q11EdgeS001G001082F00AtanP2 q11EdgeS001G001082F00AtanP3 q11EdgeS001G001082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c06e68a2cfe23b2f : q11EdgeS001G001082F00AtanP4 = N3.frac (334883108786673775875631179650733558765084403826839766956630375047703845963417316801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanP4_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP4 = N3.frac (334883108786673775875631179650733558765084403826839766956630375047703845963417316801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c06e68a2cfe23b2f
  have hBridge2 : q11EdgeS001G001082F00AtanP3 = N3.frac (440220164750916927412196054485464311383014472990057758324027601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b17a48aa24b643b8
  have hBridge3 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge10 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (440220164750916927412196054485464311383014472990057758324027601 : Int) * (760717331011303369201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (334883108786673775875631179650733558765084403826839766956630375047703845963417316801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00AtanP3 * (q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (334883108786673775875631179650733558765084403826839766956630375047703845963417316801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334883108786673775875631179650733558765084403826839766956630375047703845963417316801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (334883108786673775875631179650733558765084403826839766956630375047703845963417316801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F00AtanP3 * (q11EdgeS001G001082F00AtanDown ^ 2)) = q11EdgeS001G001082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00AtanDown ^ 2) 3 q11EdgeS001G001082F00AtanP3 q11EdgeS001G001082F00AtanP4 q11EdgeS001G001082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4eb5c2739cf5a9c : q11EdgeS001G001082F00AtanP5 = N3.frac (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanP5_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP5 = N3.frac (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4eb5c2739cf5a9c
  have hBridge2 : q11EdgeS001G001082F00AtanP4 = N3.frac (334883108786673775875631179650733558765084403826839766956630375047703845963417316801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c06e68a2cfe23b2f
  have hBridge3 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge10 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334883108786673775875631179650733558765084403826839766956630375047703845963417316801 : Int) * (760717331011303369201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00AtanP4 * (q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F00AtanP4 * (q11EdgeS001G001082F00AtanDown ^ 2)) = q11EdgeS001G001082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00AtanDown ^ 2) 4 q11EdgeS001G001082F00AtanP4 q11EdgeS001G001082F00AtanP5 q11EdgeS001G001082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4405f77f06e0eda6 : q11EdgeS001G001082F00AtanP6 = N3.frac (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanP6_exact : (q11EdgeS001G001082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G001082F00AtanP6 = N3.frac (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4405f77f06e0eda6
  have hBridge2 : q11EdgeS001G001082F00AtanP5 = N3.frac (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4eb5c2739cf5a9c
  have hBridge3 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27581104601 : Int) * (27581104601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (760717331011303369201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F00AtanDown ^ 2) = (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanDown) := pow_two q11EdgeS001G001082F00AtanDown
  have hBridge10 : (q11EdgeS001G001082F00AtanDown ^ 2) = N3.frac (760717331011303369201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254751384716966430569596759761754531298406063314082112328291598818797860663781239434270317602438483246001 : Int) * (760717331011303369201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F00AtanP5 * (q11EdgeS001G001082F00AtanDown ^ 2)) = N3.frac (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F00AtanP5 * (q11EdgeS001G001082F00AtanDown ^ 2)) = q11EdgeS001G001082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F00AtanDown ^ 2) 5 q11EdgeS001G001082F00AtanP5 q11EdgeS001G001082F00AtanP6 q11EdgeS001G001082F00AtanP5_exact hBridge19
def q11EdgeS001G001082F00AtanSeries : QI := ⟨((3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Rat) / (45045 * 2 ^ 520)), ((3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F00AtanShifted : QI := ⟨((3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Rat) / (45045 * 2 ^ 520)), ((3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F00AtanPositive : QI := ⟨((4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082F00AtanValue : QI := ⟨((212441688067 : Rat) / 137438953472), ((849766752269 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9e4cb8b456e9d989 : q11EdgeS001G001082F00AtanSeries.lo = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_458bbbf76d431166 : q11EdgeS001G001082F00AtanSeries.hi = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanSeries_exact : atser q11EdgeS001G001082F00AtanRatio = q11EdgeS001G001082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082F00AtanRatio q11EdgeS001G001082F00AtanDown q11EdgeS001G001082F00AtanUp q11EdgeS001G001082F00AtanH0 q11EdgeS001G001082F00AtanP6 q11EdgeS001G001082F00AtanSeries
    q11EdgeS001G001082F00AtanDown_exact q11EdgeS001G001082F00AtanUp_exact q11EdgeS001G001082F00AtanH0_exact q11EdgeS001G001082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00AtanDown = N3.frac (27581104601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F00AtanUp = N3.frac (13790552301) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G001082F00AtanH0 = N3.frac (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a15e380b0fb18adc
  have hBridge7 : q11EdgeS001G001082F00AtanP6 = N3.frac (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4405f77f06e0eda6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27581104601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27581104601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27581104601 : Int) * (8945619796694000575957240566875361309230250012249545943202164980305855017814518200359061498812345695128261567280053772012853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (246730075333393583874630897778309875999547832381236257974214117211474892219082944900521550956935143887504638398439362146791104909436653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanH0) = N3.frac (246730075333393583874630897778309875999547832381236257974214117211474892219082944900521550956935143887504638398439362146791104909436653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27581104601 : Int) * (193793793453324442435422317285661387827759837305306152841676232581235294851697000548381740217072259838481988457351002209815201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) = N3.frac (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) / (13 : Rat)) = N3.frac (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((246730075333393583874630897778309875999547832381236257974214117211474892219082944900521550956935143887504638398439362146791104909436653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanH0) - ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) / (13 : Rat))) = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((246730075333393583874630897778309875999547832381236257974214117211474892219082944900521550956935143887504638398439362146791104909436653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5345046888260730458001386120665637135144272244224390973855165562998654897097731754482871138205478444580623088696672619321095207660839801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3877618661098026507178936455700537070311979272418019783514654973655935572621344766291822025291539803247478833201865828346134576844887297199604837704677288206529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanH0) + ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) / (13 : Rat))) = N3.frac (3877618661098026507178936455700537070311979272418019783514654973655935572621344766291822025291539803247478833201865828346134576844887297199604837704677288206529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13790552301 : Int) * 1099511627776 - (27581104601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082F00AtanUp - q11EdgeS001G001082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3877618661098026507178936455700537070311979272418019783514654973655935572621344766291822025291539803247478833201865828346134576844887297199604837704677288206529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanH0) + ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F00AtanUp - q11EdgeS001G001082F00AtanDown)) = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082F00AtanSeries.lo = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e4cb8b456e9d989
  have hBridge52 : q11EdgeS001G001082F00AtanSeries.hi = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_458bbbf76d431166
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanH0) - ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) / (13 : Rat))) = q11EdgeS001G001082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanH0) + ((q11EdgeS001G001082F00AtanDown * q11EdgeS001G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F00AtanUp - q11EdgeS001G001082F00AtanDown)) = q11EdgeS001G001082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff23124672863385 : q11EdgeS001G001082F00AtanShifted.lo = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7310b7af6b1ccf8 : q11EdgeS001G001082F00AtanShifted.hi = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanShifted_exact : atanS q11EdgeS001G001082F00AtanReduced = q11EdgeS001G001082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082F00AtanReduced q11EdgeS001G001082F00AtanRatio q11EdgeS001G001082F00AtanIndex q11EdgeS001G001082F00AtanSeries q11EdgeS001G001082F00AtanShifted
    q11EdgeS001G001082F00AtanIndex_exact q11EdgeS001G001082F00AtanRatio_exact q11EdgeS001G001082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00AtanSeries.lo = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e4cb8b456e9d989
  have hBridge5 : q11EdgeS001G001082F00AtanSeries.hi = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_458bbbf76d431166
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082F00AtanSeries.lo) = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082F00AtanSeries.hi) = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082F00AtanShifted.lo = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff23124672863385
  have hBridge17 : q11EdgeS001G001082F00AtanShifted.hi = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7310b7af6b1ccf8
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082F00AtanSeries.lo) = q11EdgeS001G001082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082F00AtanSeries.hi) = q11EdgeS001G001082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5d700a5cc00c44c3 : q11EdgeS001G001082F00AtanPositive.lo = N3.frac (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34a586302089dd56 : q11EdgeS001G001082F00AtanPositive.hi = N3.frac (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F00AtanPositive_exact : atanP q11EdgeS001G001082F00AtanMagnitude = q11EdgeS001G001082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082F00AtanMagnitude q11EdgeS001G001082F00AtanReduced q11EdgeS001G001082F00AtanShifted q11EdgeS001G001082F00AtanPositive
    q11EdgeS001G001082F00AtanReduced_exact q11EdgeS001G001082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00AtanMagnitude = N3.frac (581350928249697286509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (581350928249697286509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566767816659697286508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082F00AtanShifted.lo = N3.frac (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff23124672863385
  have hBridge24 : q11EdgeS001G001082F00AtanShifted.hi = N3.frac (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7310b7af6b1ccf8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3877618661238645670627920325763121117528012448660465386850998599146386297867669636266958367649858991659973829042760232458498338173212751264078378516299129184449 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F00AtanShifted.hi) = N3.frac (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3877618661098026507141895280764890208238029666601806918168105167003460543172528468940241346854652522188912536214101862725190858840219355947709647915587668385599 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F00AtanShifted.lo) = N3.frac (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082F00AtanPositive.lo = N3.frac (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d700a5cc00c44c3
  have hBridge46 : q11EdgeS001G001082F00AtanPositive.hi = N3.frac (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34a586302089dd56
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F00AtanShifted.hi) = q11EdgeS001G001082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F00AtanShifted.lo) = q11EdgeS001G001082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082F00AtanValue_exact : atanI q11EdgeS001G001082F00AtanArgument = q11EdgeS001G001082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082F00AtanArgument q11EdgeS001G001082F00AtanMagnitude q11EdgeS001G001082F00AtanPositive q11EdgeS001G001082F00AtanValue
    q11EdgeS001G001082F00AtanMagnitude_exact q11EdgeS001G001082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00AtanArgument = N3.frac (581350928249697286509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (581350928249697286509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581350928249697286509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F00AtanPositive.lo = N3.frac (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d700a5cc00c44c3
  have hBridge10 : q11EdgeS001G001082F00AtanPositive.hi = N3.frac (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34a586302089dd56
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699533504536 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233645428303006908052167172291449130442703674419884703873344567050060734174995620997295505973217698995119610582842255503535501243577781593546406964377565120112748749737951232 rfl
  have hInt13 : (4558314889171281711917980865355735004543387546050155121551254154407201304489061499873929167451929317532824755972528225532236228182331612882078439131663938665724552763567874307 : Int) * 1099511627776 < ((1699533504536 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2715352170350627302642715425580534945789269144860312364972152626467746203005975685497042520203189356182114203147676612468668325178610369008197263540891273279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082F00AtanPositive.lo) = N3.frac (1699533504536) 1099511627776 := root129_rdn_cert (1699533504536 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699533504538 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233645445292102399054446538308581334106732330915201440594644475678383471873634756157819547920256984043932463707230850071745222232516099716814409190718564025878453218101428223 rfl
  have hInt17 : (4558314889173963809624948926259278270760016232684127515776615934857646741636403708423891192189012275976289283872511563331416988760478862741737140655908810784678133481816874749 : Int) * 1099511627776 ≤ (1699533504538 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2715352153361531811640436059563402742125240488364995628250852717839423465307336550336518478256150071133301350023288017900458604189672050884929261314550274374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082F00AtanPositive.hi) = N3.frac (1699533504538) 1099511627776 := root129_rup_cert (1699533504538 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082F00AtanValue.lo = N3.frac (212441688067) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G001082F00AtanValue.hi = N3.frac (849766752269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699533504536 : Int) * 137438953472 = (212441688067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082F00AtanPositive.lo) = q11EdgeS001G001082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699533504538 : Int) * 549755813888 = (849766752269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082F00AtanPositive.hi) = q11EdgeS001G001082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082F00 : EV := ⟨⟨((20975028865 : Rat) / 68719476736), ((83900115461 : Rat) / 274877906944)⟩, ⟨((586225743321 : Rat) / 549755813888), ((1172451486643 : Rat) / 1099511627776)⟩, ⟨((212441688067 : Rat) / 137438953472), ((849766752269 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G001082F00AtU_exact : edge q11EdgeS001G001082F00U q11EdgeS001G001082Y = q11EdgeS001G001082F00 := by
  refine q11Edge082_exact q11EdgeS001G001082F00U q11EdgeS001G001082Y q11EdgeS001G001082F00LogArgument q11EdgeS001G001082F00AtanArgument q11EdgeS001G001082F00LogValue q11EdgeS001G001082F00AtanValue q11EdgeS001G001082F00
    q11EdgeS001G001082F00LogArgument_exact q11EdgeS001G001082F00AtanArgument_exact q11EdgeS001G001082F00LogValue_exact q11EdgeS001G001082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F00U = N3.frac (581350928249697286509) (200202768009426205000) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (200202768009426205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200202768009426204999 rfl
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (581350928249697286509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581350928249697286509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082F00LogValue.lo = N3.frac (586225743321) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G001082F00LogValue.hi = N3.frac (1172451486643) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586225743321 : Int) * (549755813888 : Int) = (586225743321 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) = N3.frac (586225743321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172451486643 : Int) * (1099511627776 : Int) = (1172451486643 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) = N3.frac (1172451486643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082F00AtanValue.lo = N3.frac (212441688067) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G001082F00AtanValue.hi = N3.frac (849766752269) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586225743321 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36469929433 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) - (1 : Rat)) = N3.frac (36469929433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110062635669652552985650135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581350928249697286509 : Int) * (36469929433 : Int) * (110062635669652552985650135040000 : Int) = (21201827329075506242594812919397 : Int) * 200202768009426205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) - (1 : Rat))) = N3.frac (21201827329075506242594812919397) (110062635669652552985650135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42993217058458028510019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (212441688067 : Int) * (42993217058458028510019584 : Int) = (4840720067889113119578125 : Int) * 40040553601885241 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.lo) = N3.frac (4840720067889113119578125) (42993217058458028510019584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110062635669652552985650135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42993217058458028510019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110062635669652552985650135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((21201827329075506242594812919397 : Int) * 42993217058458028510019584 + (4840720067889113119578125 : Int) * 110062635669652552985650135040000) * (110062635669652552985650135040000 : Int) = (33594070702871635828714812919397 : Int) * 110062635669652552985650135040000 * 42993217058458028510019584 := rfl
  have hBridge57 : ((q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.lo)) = N3.frac (33594070702871635828714812919397) (110062635669652552985650135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172451486643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72939858867 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) - (1 : Rat)) = N3.frac (72939858867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581350928249697286509 : Int) * (72939858867 : Int) * (220125271339305105971300270080000 : Int) = (42403654658732363413439323125303 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) - (1 : Rat))) = N3.frac (42403654658732363413439323125303) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (849766752269 : Int) * (171972868233832114040078336 : Int) = (19362880271579238590171875 : Int) * 40040553601885241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.hi) = N3.frac (19362880271579238590171875) (171972868233832114040078336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((42403654658732363413439323125303 : Int) * 171972868233832114040078336 + (19362880271579238590171875 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (67188141406353788808859323125303 : Int) * 220125271339305105971300270080000 * 171972868233832114040078336 := rfl
  have hBridge77 : ((q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.hi)) = N3.frac (67188141406353788808859323125303) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110062635669652552985650135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (335600461840 : Int) * 110062635669652552985650135040000 ≤ (33594070702871635828714812919397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73370293290850463007143280771072 rfl
  have hInt80 : (33594070702871635828714812919397 : Int) * 1099511627776 < ((335600461840 : Int)+1) * 110062635669652552985650135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36692342378802089978506854268927 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.lo))) = N3.frac (335600461840) 1099511627776 := root129_rdn_cert (335600461840 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((335600461844 : Int)-1) * 220125271339305105971300270080000 < (67188141406353788808859323125303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157635479517418757216826585776127 rfl
  have hInt84 : (67188141406353788808859323125303 : Int) * 1099511627776 ≤ (335600461844 : Int) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62489791821886348754473684303872 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.hi))) = N3.frac (335600461844) 1099511627776 := root129_rup_cert (335600461844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082F00.g.lo = N3.frac (20975028865) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (335600461840 : Int) * 68719476736 = (20975028865 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.lo))) = q11EdgeS001G001082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082F00.g.hi = N3.frac (83900115461) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (335600461844 : Int) * 274877906944 = (83900115461 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F00AtanValue.hi))) = q11EdgeS001G001082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082F00.l.lo = N3.frac (586225743321) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586225743321 : Int) * 549755813888 = (586225743321 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.lo) = q11EdgeS001G001082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082F00.l.hi = N3.frac (1172451486643) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172451486643 : Int) * 1099511627776 = (1172451486643 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F00LogValue.hi) = q11EdgeS001G001082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082F00.a.lo = N3.frac (212441688067) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212441688067 : Int) * 137438953472 = (212441688067 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G001082F00AtanValue.lo = q11EdgeS001G001082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082F00.a.hi = N3.frac (849766752269) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849766752269 : Int) * 549755813888 = (849766752269 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G001082F00AtanValue.hi = q11EdgeS001G001082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082F00_exact : edge (q11EdgeS001G001082X + frequencyEdge 0) q11EdgeS001G001082Y = q11EdgeS001G001082F00 := by
  rw [q11EdgeS001G001082F00U_exact]
  exact q11EdgeS001G001082F00AtU_exact

end Li2Lean.P0.Q11Data
end
