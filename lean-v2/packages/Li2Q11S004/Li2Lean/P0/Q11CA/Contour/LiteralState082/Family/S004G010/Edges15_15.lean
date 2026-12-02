/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082E2U : Rat := ((14529291459345070729 : Rat) / 86133886866642605000)
def q11EdgeS004G010082E2LogArgument : Rat := ((3492303717916885496361402781030012591441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082E2AtanArgument : Rat := ((14529291459345070729 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082E2U_exact : q11EdgeS004G010082X - 2 = q11EdgeS004G010082E2U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 1 - (2 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (14529291459345070729 : Int) * 86133886866642605000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082X - (2 : Rat)) = N3.frac (14529291459345070729) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082E2U = N3.frac (14529291459345070729) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14529291459345070729 : Int) * 86133886866642605000 = (14529291459345070729 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X - (2 : Rat)) = q11EdgeS004G010082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082E2LogArgument_exact : q11EdgeS004G010082E2U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082E2LogArgument := by
  have hBridge1 : q11EdgeS004G010082E2U = N3.frac (14529291459345070729) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14529291459345070729 : Int) * (14529291459345070729 : Int) * (7419046466755587434695464801186025000000 : Int) = (211100310310597615072340281030012591441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082E2U * q11EdgeS004G010082E2U) = N3.frac (211100310310597615072340281030012591441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2U ^ 2) = (q11EdgeS004G010082E2U * q11EdgeS004G010082E2U) := pow_two q11EdgeS004G010082E2U
  have hBridge8 : (q11EdgeS004G010082E2U ^ 2) = N3.frac (211100310310597615072340281030012591441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211100310310597615072340281030012591441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (3492303717916885496361402781030012591441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082E2U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (3492303717916885496361402781030012591441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082E2LogArgument = N3.frac (3492303717916885496361402781030012591441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3492303717916885496361402781030012591441 : Int) * 7419046466755587434695464801186025000000 = (3492303717916885496361402781030012591441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082E2U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082E2AtanArgument_exact : q11EdgeS004G010082E2U / q11EdgeS004G010082Y = q11EdgeS004G010082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G010082E2U = N3.frac (14529291459345070729) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14529291459345070729 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (14529291459345070729 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082E2U / q11EdgeS004G010082Y) = N3.frac (14529291459345070729) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082E2AtanArgument = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14529291459345070729 : Int) * 57281789493750000000 = (14529291459345070729 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082E2U / q11EdgeS004G010082Y) = q11EdgeS004G010082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082E2LogK : Int := -1
def q11EdgeS004G010082E2LogDown : Rat := ((1035127239809 : Rat) / 1099511627776)
def q11EdgeS004G010082E2LogUp : Rat := ((517563619905 : Rat) / 549755813888)
def q11EdgeS004G010082E2LogY : Rat := ((-64384387967 : Rat) / 2134638867585)
theorem q11EdgeS004G010082E2LogK_exact : logRed q11EdgeS004G010082E2LogArgument = q11EdgeS004G010082E2LogK := by
  have hBridge1 : q11EdgeS004G010082E2LogArgument = N3.frac (3492303717916885496361402781030012591441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-816916386466309075644688079297533741839 : Int) * 3492303717916885496361402781030012591441 + (384540000722104235160655855556710184635 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082E2LogArgument.num = (3492303717916885496361402781030012591441 : Int) ∧ q11EdgeS004G010082E2LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-816916386466309075644688079297533741839) (384540000722104235160655855556710184635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3492303717916885496361402781030012591441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3492303717916885496361402781030012591441 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3492303717916885496361402781030012591441 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3709523233377793717347732400593012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3492303717916885496361402781030012591441 : Int) * 2 * (3709523233377793717347732400593012500000 : Int) = (3492303717916885496361402781030012591441 : Int) * 7419046466755587434695464801186025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G010082E2LogArgument / pow2z (-1 : Int)) = N3.frac (3492303717916885496361402781030012591441) (3709523233377793717347732400593012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3709523233377793717347732400593012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3709523233377793717347732400593012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (3492303717916885496361402781030012591441 : Int) * 3 ≤ (4 : Int) * 3709523233377793717347732400593012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4361181779760518380306721259282012225677 rfl
  have hBridge43 : (q11EdgeS004G010082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3709523233377793717347732400593012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3709523233377793717347732400593012499999 rfl
  have hInt46 : (2 : Int) * 3709523233377793717347732400593012500000 ≤ (3492303717916885496361402781030012591441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3057864686995069054388743541904012774323 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (131 : Int) - 132 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G010082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3492303717916885496361402781030012591441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G010082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G010082E2LogDown_exact : rdn (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK) = q11EdgeS004G010082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G010082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G010082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G010082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G010082E2LogArgument = N3.frac (3492303717916885496361402781030012591441) (7419046466755587434695464801186025000000) := rfl
  have hInt11 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709523233377793717347732400593012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3492303717916885496361402781030012591441 : Int) * 2 * (3709523233377793717347732400593012500000 : Int) = (3492303717916885496361402781030012591441 : Int) * 7419046466755587434695464801186025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK) = N3.frac (3492303717916885496361402781030012591441) (3709523233377793717347732400593012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3709523233377793717347732400593012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1035127239809 : Int) * 3709523233377793717347732400593012500000 ≤ (3492303717916885496361402781030012591441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258957628191936878079934427835342965216 rfl
  have hInt19 : (3492303717916885496361402781030012591441 : Int) * 1099511627776 < ((1035127239809 : Int)+1) * 3709523233377793717347732400593012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2450565605185856839267797972757669534783 rfl
  have hBridge20 : (rdn (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK)) = N3.frac (1035127239809) 1099511627776 := root129_rdn_cert (1035127239809 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G010082E2LogDown = N3.frac (1035127239809) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1035127239809 : Int) * 1099511627776 = (1035127239809 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK)) = q11EdgeS004G010082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G010082E2LogUp_exact : rup (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK) = q11EdgeS004G010082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G010082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G010082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G010082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G010082E2LogArgument = N3.frac (3492303717916885496361402781030012591441) (7419046466755587434695464801186025000000) := rfl
  have hInt18 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3709523233377793717347732400593012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3492303717916885496361402781030012591441 : Int) * 2 * (3709523233377793717347732400593012500000 : Int) = (3492303717916885496361402781030012591441 : Int) * 7419046466755587434695464801186025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK) = N3.frac (3492303717916885496361402781030012591441) (3709523233377793717347732400593012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3709523233377793717347732400593012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1035127239810 : Int)-1) * 3709523233377793717347732400593012500000 < (3492303717916885496361402781030012591441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258957628191936878079934427835342965215 rfl
  have hInt26 : (3492303717916885496361402781030012591441 : Int) * 1099511627776 ≤ (1035127239810 : Int) * 3709523233377793717347732400593012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2450565605185856839267797972757669534784 rfl
  have hBridge27 : (rup (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK)) = N3.frac (1035127239810) 1099511627776 := root129_rup_cert (1035127239810 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G010082E2LogUp = N3.frac (517563619905) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1035127239810 : Int) * 549755813888 = (517563619905 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G010082E2LogArgument / pow2z q11EdgeS004G010082E2LogK)) = q11EdgeS004G010082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G010082E2LogY_exact : logCoordinate q11EdgeS004G010082E2LogDown = q11EdgeS004G010082E2LogY := by
  have hBridge1 : q11EdgeS004G010082E2LogDown = N3.frac (1035127239809) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1035127239809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-64384387967 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082E2LogDown - (1 : Rat)) = N3.frac (-64384387967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1035127239809 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2134638867585 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082E2LogDown + (1 : Rat)) = N3.frac (2134638867585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64384387967 : Int) * 1099511627776 * (2134638867585 : Int) = (-64384387967 : Int) * 1099511627776 * (2134638867585 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082E2LogDown - (1 : Rat)) / (q11EdgeS004G010082E2LogDown + (1 : Rat))) = N3.frac (-64384387967) (2134638867585) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082E2LogDown = ((q11EdgeS004G010082E2LogDown - (1 : Rat)) / (q11EdgeS004G010082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082E2LogDown = N3.frac (-64384387967) (2134638867585) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt23 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64384387967 : Int) * 2134638867585 = (-64384387967 : Int) * 2134638867585 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082E2LogDown = q11EdgeS004G010082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082E2LogH0 : Rat := ((2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636 : Rat) / 2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875)
def q11EdgeS004G010082E2LogH1 : Rat := ((175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649 : Rat) / 526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875)
def q11EdgeS004G010082E2LogH2 : Rat := ((23142430269758168541189589949997327846399933449408856499414891485284976416 : Rat) / 115636956455529318131043432725374063734155085932135551246411588594566421875)
def q11EdgeS004G010082E2LogH3 : Rat := ((3627915804137202851227601689603005459534441340169 : Rat) / 25377441012367201650452064296012976100122948661875)
def q11EdgeS004G010082E2LogH4 : Rat := ((619269409750311720624596 : Rat) / 5569279338338920311228275)
def q11EdgeS004G010082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082E2LogP1 : Rat := ((4145349413885174393089 : Rat) / 4556683095004571163732225)
def q11EdgeS004G010082E2LogP2 : Rat := ((17183921763198158871371768519694479490961921 : Rat) / 20763360828300437714006234424010616809191503450625)
def q11EdgeS004G010082E2LogP3 : Rat := ((71233360009322180397749492192496095913508694849818349081984563969 : Rat) / 94612055281796714834490081320760597600672343035383632837973117941008890625)
def q11EdgeS004G010082E2LogP4 : Rat := ((295287167163715321253632968397055853572805642626332608523846258274496726911925872010241 : Rat) / 431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625)
def q11EdgeS004G010082E2LogP5 : Rat := ((1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449 : Rat) / 1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625)
def q11EdgeS004G010082E2LogP6 : Rat := ((5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961 : Rat) / 8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625)
theorem q11EdgeS004G010082E2LogH6_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 6 0 = q11EdgeS004G010082E2LogH6 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082E2LogH5_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 5 1 = q11EdgeS004G010082E2LogH5 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145349413885174393089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4556683095004571163732225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH6)) = q11EdgeS004G010082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 5 0 q11EdgeS004G010082E2LogH6 q11EdgeS004G010082E2LogH5 q11EdgeS004G010082E2LogH6_exact hBridge32
theorem q11EdgeS004G010082E2LogH4_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 4 2 = q11EdgeS004G010082E2LogH4 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH4 = N3.frac (619269409750311720624596) (5569279338338920311228275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50123514045050282801054475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145349413885174393089 : Int) * (1 : Int) * (50123514045050282801054475 : Int) = (4145349413885174393089 : Int) * 4556683095004571163732225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH5) = N3.frac (4145349413885174393089) (50123514045050282801054475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50123514045050282801054475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5569279338338920311228275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50123514045050282801054475 + (4145349413885174393089 : Int) * 9) * (5569279338338920311228275 : Int) = (619269409750311720624596 : Int) * 9 * 50123514045050282801054475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH5)) = N3.frac (619269409750311720624596) (5569279338338920311228275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5569279338338920311228275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5569279338338920311228275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619269409750311720624596 : Int) * 5569279338338920311228275 = (619269409750311720624596 : Int) * 5569279338338920311228275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH5)) = q11EdgeS004G010082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 4 1 q11EdgeS004G010082E2LogH5 q11EdgeS004G010082E2LogH4 q11EdgeS004G010082E2LogH5_exact hBridge32
theorem q11EdgeS004G010082E2LogH3_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 3 3 = q11EdgeS004G010082E2LogH3 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH3 = N3.frac (3627915804137202851227601689603005459534441340169) (25377441012367201650452064296012976100122948661875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E2LogH4 = N3.frac (619269409750311720624596) (5569279338338920311228275) := rfl
  have hInt19 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5569279338338920311228275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25377441012367201650452064296012976100122948661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145349413885174393089 : Int) * (619269409750311720624596 : Int) * (25377441012367201650452064296012976100122948661875 : Int) = (2567088084745472591592504458294588088305817044 : Int) * 4556683095004571163732225 * 5569279338338920311228275 := rfl
  have hBridge23 : ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH4) = N3.frac (2567088084745472591592504458294588088305817044) (25377441012367201650452064296012976100122948661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25377441012367201650452064296012976100122948661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25377441012367201650452064296012976100122948661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25377441012367201650452064296012976100122948661875 + (2567088084745472591592504458294588088305817044 : Int) * 7) * (25377441012367201650452064296012976100122948661875 : Int) = (3627915804137202851227601689603005459534441340169 : Int) * 7 * 25377441012367201650452064296012976100122948661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH4)) = N3.frac (3627915804137202851227601689603005459534441340169) (25377441012367201650452064296012976100122948661875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25377441012367201650452064296012976100122948661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25377441012367201650452064296012976100122948661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3627915804137202851227601689603005459534441340169 : Int) * 25377441012367201650452064296012976100122948661875 = (3627915804137202851227601689603005459534441340169 : Int) * 25377441012367201650452064296012976100122948661875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH4)) = q11EdgeS004G010082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 3 2 q11EdgeS004G010082E2LogH4 q11EdgeS004G010082E2LogH3 q11EdgeS004G010082E2LogH4_exact hBridge32
theorem q11EdgeS004G010082E2LogH2_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 2 4 = q11EdgeS004G010082E2LogH2 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH2 = N3.frac (23142430269758168541189589949997327846399933449408856499414891485284976416) (115636956455529318131043432725374063734155085932135551246411588594566421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E2LogH3 = N3.frac (3627915804137202851227601689603005459534441340169) (25377441012367201650452064296012976100122948661875) := rfl
  have hInt19 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25377441012367201650452064296012976100122948661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145349413885174393089 : Int) * (3627915804137202851227601689603005459534441340169 : Int) * (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) = (15038978652304914980903404922515099568916262981746250132573766371692041 : Int) * 4556683095004571163732225 * 25377441012367201650452064296012976100122948661875 := rfl
  have hBridge23 : ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH3) = N3.frac (15038978652304914980903404922515099568916262981746250132573766371692041) (115636956455529318131043432725374063734155085932135551246411588594566421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115636956455529318131043432725374063734155085932135551246411588594566421875 + (15038978652304914980903404922515099568916262981746250132573766371692041 : Int) * 5) * (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) = (23142430269758168541189589949997327846399933449408856499414891485284976416 : Int) * 5 * 115636956455529318131043432725374063734155085932135551246411588594566421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH3)) = N3.frac (23142430269758168541189589949997327846399933449408856499414891485284976416) (115636956455529318131043432725374063734155085932135551246411588594566421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23142430269758168541189589949997327846399933449408856499414891485284976416 : Int) * 115636956455529318131043432725374063734155085932135551246411588594566421875 = (23142430269758168541189589949997327846399933449408856499414891485284976416 : Int) * 115636956455529318131043432725374063734155085932135551246411588594566421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH3)) = q11EdgeS004G010082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 2 3 q11EdgeS004G010082E2LogH3 q11EdgeS004G010082E2LogH2 q11EdgeS004G010082E2LogH3_exact hBridge32
theorem q11EdgeS004G010082E2LogH1_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 1 5 = q11EdgeS004G010082E2LogH1 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH1 = N3.frac (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649) (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E2LogH2 = N3.frac (23142430269758168541189589949997327846399933449408856499414891485284976416) (115636956455529318131043432725374063734155085932135551246411588594566421875) := rfl
  have hInt19 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115636956455529318131043432725374063734155085932135551246411588594566421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145349413885174393089 : Int) * (23142430269758168541189589949997327846399933449408856499414891485284976416 : Int) * (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) = (95933459754620542282813022410179790121716176821354888991501230099675844777880366581242478389024 : Int) * 4556683095004571163732225 * 115636956455529318131043432725374063734155085932135551246411588594566421875 := rfl
  have hBridge23 : ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH2) = N3.frac (95933459754620542282813022410179790121716176821354888991501230099675844777880366581242478389024) (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 + (95933459754620542282813022410179790121716176821354888991501230099675844777880366581242478389024 : Int) * 3) * (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) = (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649 : Int) * 3 * 526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH2)) = N3.frac (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649) (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649 : Int) * 526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 = (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649 : Int) * 526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH2)) = q11EdgeS004G010082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 1 4 q11EdgeS004G010082E2LogH2 q11EdgeS004G010082E2LogH1 q11EdgeS004G010082E2LogH2_exact hBridge32
theorem q11EdgeS004G010082E2LogH0_exact : hsum (q11EdgeS004G010082E2LogY ^ 2) 0 6 = q11EdgeS004G010082E2LogH0 := by
  have hBridge1 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt2 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge6 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge8 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E2LogH0 = N3.frac (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636) (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E2LogH1 = N3.frac (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649) (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875) := rfl
  have hInt19 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4145349413885174393089 : Int) * (175736255005984673430968480294272707666270899771445561220940291730251601831580924570705838772529649 : Int) * (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) = (728488181687434110362718107176458823868268174397691752629731675097996048565085777883712451451642449711068653778833195761 : Int) * 4556683095004571163732225 * 526920964638690158666057001815587583628447550783872618995846371500455777960409132612373788882421875 := rfl
  have hBridge23 : ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH1) = N3.frac (728488181687434110362718107176458823868268174397691752629731675097996048565085777883712451451642449711068653778833195761) (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 + (728488181687434110362718107176458823868268174397691752629731675097996048565085777883712451451642449711068653778833195761 : Int) * 1) * (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) = (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636 : Int) * 1 * 2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH1)) = N3.frac (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636) (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636 : Int) * 2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 = (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636 : Int) * 2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082E2LogY ^ 2) * q11EdgeS004G010082E2LogH1)) = q11EdgeS004G010082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 0 5 q11EdgeS004G010082E2LogH1 q11EdgeS004G010082E2LogH0 q11EdgeS004G010082E2LogH1_exact hBridge32
theorem q11EdgeS004G010082E2LogP0_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082E2LogP0 := by
  have hBridge1 : q11EdgeS004G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082E2LogP1_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082E2LogP1 := by
  have hBridge1 : q11EdgeS004G010082E2LogP1 = N3.frac (4145349413885174393089) (4556683095004571163732225) := rfl
  have hBridge2 : q11EdgeS004G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt4 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge8 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge10 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4145349413885174393089 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 1 * 4556683095004571163732225 := rfl
  have hBridge15 : (q11EdgeS004G010082E2LogP0 * (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4145349413885174393089 : Int) * 4556683095004571163732225 = (4145349413885174393089 : Int) * 4556683095004571163732225 := rfl
  have hBridge19 : (q11EdgeS004G010082E2LogP0 * (q11EdgeS004G010082E2LogY ^ 2)) = q11EdgeS004G010082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 0 q11EdgeS004G010082E2LogP0 q11EdgeS004G010082E2LogP1 q11EdgeS004G010082E2LogP0_exact hBridge19
theorem q11EdgeS004G010082E2LogP2_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082E2LogP2 := by
  have hBridge1 : q11EdgeS004G010082E2LogP2 = N3.frac (17183921763198158871371768519694479490961921) (20763360828300437714006234424010616809191503450625) := rfl
  have hBridge2 : q11EdgeS004G010082E2LogP1 = N3.frac (4145349413885174393089) (4556683095004571163732225) := rfl
  have hBridge3 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt4 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge8 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge10 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge9.trans hBridge8
  have hInt11 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20763360828300437714006234424010616809191503450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4145349413885174393089 : Int) * (4145349413885174393089 : Int) * (20763360828300437714006234424010616809191503450625 : Int) = (17183921763198158871371768519694479490961921 : Int) * 4556683095004571163732225 * 4556683095004571163732225 := rfl
  have hBridge15 : (q11EdgeS004G010082E2LogP1 * (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (17183921763198158871371768519694479490961921) (20763360828300437714006234424010616809191503450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20763360828300437714006234424010616809191503450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20763360828300437714006234424010616809191503450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17183921763198158871371768519694479490961921 : Int) * 20763360828300437714006234424010616809191503450625 = (17183921763198158871371768519694479490961921 : Int) * 20763360828300437714006234424010616809191503450625 := rfl
  have hBridge19 : (q11EdgeS004G010082E2LogP1 * (q11EdgeS004G010082E2LogY ^ 2)) = q11EdgeS004G010082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 1 q11EdgeS004G010082E2LogP1 q11EdgeS004G010082E2LogP2 q11EdgeS004G010082E2LogP1_exact hBridge19
theorem q11EdgeS004G010082E2LogP3_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082E2LogP3 := by
  have hBridge1 : q11EdgeS004G010082E2LogP3 = N3.frac (71233360009322180397749492192496095913508694849818349081984563969) (94612055281796714834490081320760597600672343035383632837973117941008890625) := rfl
  have hBridge2 : q11EdgeS004G010082E2LogP2 = N3.frac (17183921763198158871371768519694479490961921) (20763360828300437714006234424010616809191503450625) := rfl
  have hBridge3 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt4 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge8 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge10 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge9.trans hBridge8
  have hInt11 : (20763360828300437714006234424010616809191503450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94612055281796714834490081320760597600672343035383632837973117941008890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17183921763198158871371768519694479490961921 : Int) * (4145349413885174393089 : Int) * (94612055281796714834490081320760597600672343035383632837973117941008890625 : Int) = (71233360009322180397749492192496095913508694849818349081984563969 : Int) * 20763360828300437714006234424010616809191503450625 * 4556683095004571163732225 := rfl
  have hBridge15 : (q11EdgeS004G010082E2LogP2 * (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (71233360009322180397749492192496095913508694849818349081984563969) (94612055281796714834490081320760597600672343035383632837973117941008890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94612055281796714834490081320760597600672343035383632837973117941008890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94612055281796714834490081320760597600672343035383632837973117941008890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71233360009322180397749492192496095913508694849818349081984563969 : Int) * 94612055281796714834490081320760597600672343035383632837973117941008890625 = (71233360009322180397749492192496095913508694849818349081984563969 : Int) * 94612055281796714834490081320760597600672343035383632837973117941008890625 := rfl
  have hBridge19 : (q11EdgeS004G010082E2LogP2 * (q11EdgeS004G010082E2LogY ^ 2)) = q11EdgeS004G010082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 2 q11EdgeS004G010082E2LogP2 q11EdgeS004G010082E2LogP3 q11EdgeS004G010082E2LogP2_exact hBridge19
theorem q11EdgeS004G010082E2LogP4_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082E2LogP4 := by
  have hBridge1 : q11EdgeS004G010082E2LogP4 = N3.frac (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241) (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625) := rfl
  have hBridge2 : q11EdgeS004G010082E2LogP3 = N3.frac (71233360009322180397749492192496095913508694849818349081984563969) (94612055281796714834490081320760597600672343035383632837973117941008890625) := rfl
  have hBridge3 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt4 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge8 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge10 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge9.trans hBridge8
  have hInt11 : (94612055281796714834490081320760597600672343035383632837973117941008890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71233360009322180397749492192496095913508694849818349081984563969 : Int) * (4145349413885174393089 : Int) * (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 : Int) = (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241 : Int) * 94612055281796714834490081320760597600672343035383632837973117941008890625 * 4556683095004571163732225 := rfl
  have hBridge15 : (q11EdgeS004G010082E2LogP3 * (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241) (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241 : Int) * 431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 = (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241 : Int) * 431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 := rfl
  have hBridge19 : (q11EdgeS004G010082E2LogP3 * (q11EdgeS004G010082E2LogY ^ 2)) = q11EdgeS004G010082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 3 q11EdgeS004G010082E2LogP3 q11EdgeS004G010082E2LogP4 q11EdgeS004G010082E2LogP3_exact hBridge19
theorem q11EdgeS004G010082E2LogP5_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082E2LogP5 := by
  have hBridge1 : q11EdgeS004G010082E2LogP5 = N3.frac (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449) (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625) := rfl
  have hBridge2 : q11EdgeS004G010082E2LogP4 = N3.frac (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241) (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625) := rfl
  have hBridge3 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt4 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge8 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge10 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge9.trans hBridge8
  have hInt11 : (431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (295287167163715321253632968397055853572805642626332608523846258274496726911925872010241 : Int) * (4145349413885174393089 : Int) * (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 : Int) = (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449 : Int) * 431117152886201038908592092394571659332366177914077597360237940318554727422152926682851281812890625 * 4556683095004571163732225 := rfl
  have hBridge15 : (q11EdgeS004G010082E2LogP4 * (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449) (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449 : Int) * 1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 = (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449 : Int) * 1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 := rfl
  have hBridge19 : (q11EdgeS004G010082E2LogP4 * (q11EdgeS004G010082E2LogY ^ 2)) = q11EdgeS004G010082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 4 q11EdgeS004G010082E2LogP4 q11EdgeS004G010082E2LogP5 q11EdgeS004G010082E2LogP4_exact hBridge19
theorem q11EdgeS004G010082E2LogP6_exact : (q11EdgeS004G010082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082E2LogP6 := by
  have hBridge1 : q11EdgeS004G010082E2LogP6 = N3.frac (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961) (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625) := rfl
  have hBridge2 : q11EdgeS004G010082E2LogP5 = N3.frac (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449) (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625) := rfl
  have hBridge3 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hInt4 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge8 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge10 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge9.trans hBridge8
  have hInt11 : (1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224068485329920820838965648655238258973469255784898744073803478000377239626844400848346616251355169567624449 : Int) * (4145349413885174393089 : Int) * (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 : Int) = (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961 : Int) * 1964464242523053439859832340336741822115582441474443700639186921142494727347937780953743828361359953275760813373490712890625 * 4556683095004571163732225 := rfl
  have hBridge15 : (q11EdgeS004G010082E2LogP5 * (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961) (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961 : Int) * 8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 = (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961 : Int) * 8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 := rfl
  have hBridge19 : (q11EdgeS004G010082E2LogP5 * (q11EdgeS004G010082E2LogY ^ 2)) = q11EdgeS004G010082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2LogY ^ 2) 5 q11EdgeS004G010082E2LogP5 q11EdgeS004G010082E2LogP6 q11EdgeS004G010082E2LogP5_exact hBridge19
def q11EdgeS004G010082E2LogPositive : QI := ⟨((-207117460219 : Rat) / 274877906944), ((-828469840873 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082E2LogPositive_exact : logPos q11EdgeS004G010082E2LogArgument q11EdgeS004G010082E2LogK = q11EdgeS004G010082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082E2LogArgument q11EdgeS004G010082E2LogK q11EdgeS004G010082E2LogDown q11EdgeS004G010082E2LogUp q11EdgeS004G010082E2LogY q11EdgeS004G010082E2LogH0 q11EdgeS004G010082E2LogP6 q11EdgeS004G010082E2LogPositive
    q11EdgeS004G010082E2LogDown_exact q11EdgeS004G010082E2LogUp_exact q11EdgeS004G010082E2LogY_exact q11EdgeS004G010082E2LogH0_exact q11EdgeS004G010082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E2LogDown = N3.frac (1035127239809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082E2LogUp = N3.frac (517563619905) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082E2LogY = N3.frac (-64384387967) (2134638867585) := rfl
  have hBridge7 : q11EdgeS004G010082E2LogH0 = N3.frac (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636) (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875) := rfl
  have hBridge8 : q11EdgeS004G010082E2LogP6 = N3.frac (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961) (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1035127239809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035127239808 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2134638867585 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2134638867584 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64384387967 : Int) * 1 < (0 : Int) * 2134638867585 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64384387966 rfl
  have hBridge16 : q11EdgeS004G010082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082E2LogY) = N3.frac (64384387967) (2134638867585) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64384387967) (2134638867585))
  have hInt18 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64384387967 : Int) * (2401740340154308305050157800740972019187357918865384436978302635293702662807155706943570613782002696453418729443600815617636 : Int) * (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) = (-154634581856489534558879545237478222556050220309918620037014898031888259234116894339633006174000778770697046420001000958203508951386012 : Int) * 2134638867585 * 2401011851972620870939795082633795560363489650690986745225672903618604666758590621165686901330551054003707660789821982421875 := rfl
  have hBridge22 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0) = N3.frac (-154634581856489534558879545237478222556050220309918620037014898031888259234116894339633006174000778770697046420001000958203508951386012) (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-154634581856489534558879545237478222556050220309918620037014898031888259234116894339633006174000778770697046420001000958203508951386012 : Int) * (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) = (-309269163712979069117759090474956445112100440619837240074029796063776518468233788679266012348001557541394092840002001916407017902772024 : Int) * 1 * 5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) = N3.frac (-309269163712979069117759090474956445112100440619837240074029796063776518468233788679266012348001557541394092840002001916407017902772024) (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19108093889410954823161431326668962290595203347752227140008564816045768496417231236486340481007601375342095887641495950060326897774099945990017391530074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64384387967 : Int) * (5074191578217700464602568581698712278061732496929010519652976724323069533128541062498771461051264465391067569962403091187053032961 : Int) * (19108093889410954823161431326668962290595203347752227140008564816045768496417231236486340481007601375342095887641495950060326897774099945990017391530074462890625 : Int) = (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * 2134638867585 * 8951441004645757644889571433259470863995288104306302598110323733813673276537521402542648662697732050460188045532427730982496288984388485293212890625 := rfl
  have hBridge32 : ((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) = N3.frac (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287) (19108093889410954823161431326668962290595203347752227140008564816045768496417231236486340481007601375342095887641495950060326897774099945990017391530074462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2134638867585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64384387967 : Int) * (-64384387967 : Int) * (4556683095004571163732225 : Int) = (4145349413885174393089 : Int) * 2134638867585 * 2134638867585 := rfl
  have hBridge37 : (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) = N3.frac (4145349413885174393089) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082E2LogY ^ 2) = (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogY) := pow_two q11EdgeS004G010082E2LogY
  have hBridge39 : (q11EdgeS004G010082E2LogY ^ 2) = N3.frac (4145349413885174393089) (4556683095004571163732225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4556683095004571163732225 - (4145349413885174393089 : Int) * 1) * (4556683095004571163732225 : Int) = (4552537745590685989339136 : Int) * 1 * 4556683095004571163732225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2)) = N3.frac (4552537745590685989339136) (4556683095004571163732225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19108093889410954823161431326668962290595203347752227140008564816045768496417231236486340481007601375342095887641495950060326897774099945990017391530074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4556683095004571163732225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19090710691116614557556891723312821508476074118560055908555323471251732109299812023307185102964723540171410355585740839146365706026161065930538981785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4552537745590685989339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * 4556683095004571163732225 * (19090710691116614557556891723312821508476074118560055908555323471251732109299812023307185102964723540171410355585740839146365706026161065930538981785600000000000 : Int) = (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * 19108093889410954823161431326668962290595203347752227140008564816045768496417231236486340481007601375342095887641495950060326897774099945990017391530074462890625 * (4552537745590685989339136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))) = N3.frac (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287) (19090710691116614557556891723312821508476074118560055908555323471251732109299812023307185102964723540171410355585740839146365706026161065930538981785600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19090710691116614557556891723312821508476074118560055908555323471251732109299812023307185102964723540171410355585740839146365706026161065930538981785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * (9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 : Int) = (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * 1 * 19090710691116614557556891723312821508476074118560055908555323471251732109299812023307185102964723540171410355585740839146365706026161065930538981785600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2)))) = N3.frac (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287) (9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G010082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G010082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G010082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G010082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((517563619905 : Int) * 1099511627776 - (1035127239809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082E2LogUp - q11EdgeS004G010082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1035127239809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1035127239809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1035127239809 : Int) = (1 : Int) * 1099511627776 * (1035127239809 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082E2LogUp - q11EdgeS004G010082E2LogDown) / q11EdgeS004G010082E2LogDown) = N3.frac (1) (1035127239809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20999781760228276013312580895644103659323681530416061499410855818376905320229793225637903613261195894188551391144314923061002276628777172523592879964160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-309269163712979069117759090474956445112100440619837240074029796063776518468233788679266012348001557541394092840002001916407017902772024 : Int) * 9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 - (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * 5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875) * (20999781760228276013312580895644103659323681530416061499410855818376905320229793225637903613261195894188551391144314923061002276628777172523592879964160000000000 : Int) = (-1267163587215542269162842515118352650927256075179290912191316511422070494392498563301406408016131017140189621975129084822136666268454873406147342626744744334769 : Int) * 5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 * 9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) = N3.frac (-1267163587215542269162842515118352650927256075179290912191316511422070494392498563301406408016131017140189621975129084822136666268454873406147342626744744334769) (20999781760228276013312580895644103659323681530416061499410855818376905320229793225637903613261195894188551391144314923061002276628777172523592879964160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20999781760228276013312580895644103659323681530416061499410855818376905320229793225637903613261195894188551391144314923061002276628777172523592879964160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1267163587215542269162842515118352650927256075179290912191316511422070494392498563301406408016131017140189621975129084822136666268454873406147342626744744334769 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 20999781760228276013312580895644103659323681530416061499410855818376905320229793225637903613261195894188551391144314923061002276628777172523592879964160000000000) * (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 : Int) = (-772612456381442248022148199220847557752868155621705716912999815326227699226856374497889889709566200379929831545703493336000250340444309612566030011410113890632924997581 : Int) * 20999781760228276013312580895644103659323681530416061499410855818376905320229793225637903613261195894188551391144314923061002276628777172523592879964160000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogK : Rat) * L2.hi)) = N3.frac (-772612456381442248022148199220847557752868155621705716912999815326227699226856374497889889709566200379929831545703493336000250340444309612566030011410113890632924997581) (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-309269163712979069117759090474956445112100440619837240074029796063776518468233788679266012348001557541394092840002001916407017902772024 : Int) * 9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 + (326698719190852453099567926028814827215032967858449049354761531625237314269265547048611296209192041015659338800771276226627301041565062780287 : Int) * 5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875) * (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 : Int) = (-6335817936077711338626840753393009286445786003262528362225857264224473386157739120751811126156813050631499593273420521766177877725306290044936090219292340507531 : Int) * 5125293220752999064367460609905356854224720058929875158594775312250037114587354176135723619714915131682502701419774903250771025732421875 * 9545355345558307278778445861656410754238037059280027954277661735625866054649906011653592551482361770085705177792870419573182853013080532965269490892800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) = N3.frac (-6335817936077711338626840753393009286445786003262528362225857264224473386157739120751811126156813050631499593273420521766177877725306290044936090219292340507531) (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1035127239809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6335817936077711338626840753393009286445786003262528362225857264224473386157739120751811126156813050631499593273420521766177877725306290044936090219292340507531 : Int) * 1035127239809 + (1 : Int) * 104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000) * (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 : Int) = (-6335817935976275587771211054690472797375703191308894309725002961979739250071600815094236717711348674600404444726385926938777545542628463085194067768092340507531 : Int) * 104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 * 1035127239809 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogUp - q11EdgeS004G010082E2LogDown) / q11EdgeS004G010082E2LogDown)) = N3.frac (-6335817935976275587771211054690472797375703191308894309725002961979739250071600815094236717711348674600404444726385926938777545542628463085194067768092340507531) (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6335817935976275587771211054690472797375703191308894309725002961979739250071600815094236717711348674600404444726385926938777545542628463085194067768092340507531 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000) * (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 : Int) = (-772612456380451664446484132524534746841470303189422701585576006705302957728927211602336375559464097086680484053363986728159932540098924079745252113472855423553511282739 : Int) * 104998908801141380066562904478220518296618407652080307497054279091884526601148966128189518066305979470942756955721574615305011383143885862617964399820800000000000 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogUp - q11EdgeS004G010082E2LogDown) / q11EdgeS004G010082E2LogDown)) + ((q11EdgeS004G010082E2LogK : Rat) * L2.lo)) = N3.frac (-772612456380451664446484132524534746841470303189422701585576006705302957728927211602336375559464097086680484053363986728159932540098924079745252113472855423553511282739) (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-828469840876 : Int) * 1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 ≤ (-772612456381442248022148199220847557752868155621705716912999815326227699226856374497889889709566200379929831545703493336000250340444309612566030011410113890632924997581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011352608127286518477796165845417397744254130843578240203118240862868470630067164429196834979505425070858169704949516551998787367748124381880429592644197009593827590144 rfl
  have hInt115 : (-772612456381442248022148199220847557752868155621705716912999815326227699226856374497889889709566200379929831545703493336000250340444309612566030011410113890632924997581 : Int) * 1099511627776 < ((-828469840876 : Int)+1) * 1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14027360633859771234732198199704851246160006383768512697802453393816359459278207916403927386763905700067191190768985550589214420766385995248128999355802990406172409855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogK : Rat) * L2.hi))) = N3.frac (-828469840876) 1099511627776 := root129_rdn_cert (-828469840876 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-828469840873 : Int)-1) * 1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 < (-772612456380451664446484132524534746841470303189422701585576006705302957728927211602336375559464097086680484053363986728159932540098924079745252113472855423553511282739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49750830331562372467468820228319739133564850962194163811741111129609238882482235433808098808847097081082048732728420885725405992773683063181962265968879275260338241535 rfl
  have hInt119 : (-772612456380451664446484132524534746841470303189422701585576006705302957728927211602336375559464097086680484053363986728159932540098924079745252113472855423553511282739 : Int) * 1099511627776 ≤ (-828469840873 : Int) * 1025379968761146289712528364045122248990414137227346752900920694256684830089345372345600762366269330770925360895718502102588001788514510377128558592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 975629138429583917245059543816802509856849286265152589089179583127075591206863136911792663557422233689843312162990081216862595795740827313946596326031120724739661758464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogUp - q11EdgeS004G010082E2LogDown) / q11EdgeS004G010082E2LogDown)) + ((q11EdgeS004G010082E2LogK : Rat) * L2.lo))) = N3.frac (-828469840873) 1099511627776 := root129_rup_cert (-828469840873 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082E2LogPositive.lo = N3.frac (-207117460219) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G010082E2LogPositive.hi = N3.frac (-828469840873) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-828469840876 : Int) * 274877906944 = (-207117460219 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogK : Rat) * L2.hi))) = q11EdgeS004G010082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-828469840873 : Int) * 1099511627776 = (-828469840873 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082E2LogY * q11EdgeS004G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082E2LogY) * q11EdgeS004G010082E2LogP6) / ((1 : Rat) - (q11EdgeS004G010082E2LogY ^ 2))))) + ((q11EdgeS004G010082E2LogUp - q11EdgeS004G010082E2LogDown) / q11EdgeS004G010082E2LogDown)) + ((q11EdgeS004G010082E2LogK : Rat) * L2.lo))) = q11EdgeS004G010082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082E2LogValue : QI := ⟨((-207117460219 : Rat) / 274877906944), ((-828469840873 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082E2LogValue_exact : logI q11EdgeS004G010082E2LogArgument = q11EdgeS004G010082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082E2LogArgument q11EdgeS004G010082E2LogK q11EdgeS004G010082E2LogPositive q11EdgeS004G010082E2LogValue q11EdgeS004G010082E2LogK_exact q11EdgeS004G010082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E2LogArgument = N3.frac (3492303717916885496361402781030012591441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (3492303717916885496361402781030012591441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492303717916885496361402781030012591440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082E2LogPositive.lo = N3.frac (-207117460219) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G010082E2LogPositive.hi = N3.frac (-828469840873) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082E2LogValue.lo = N3.frac (-207117460219) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G010082E2LogValue.hi = N3.frac (-828469840873) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-207117460219 : Int) * 274877906944 = (-207117460219 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G010082E2LogPositive.lo = q11EdgeS004G010082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-828469840873 : Int) * 1099511627776 = (-828469840873 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082E2LogPositive.hi = q11EdgeS004G010082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082E2AtanMagnitude : Rat := ((14529291459345070729 : Rat) / 57281789493750000000)
def q11EdgeS004G010082E2AtanReduced : Rat := ((14529291459345070729 : Rat) / 57281789493750000000)
def q11EdgeS004G010082E2AtanRatio : Rat := ((835376343630282916 : Rat) / 243656449434345070729)
def q11EdgeS004G010082E2AtanDown : Rat := ((942419137 : Rat) / 274877906944)
def q11EdgeS004G010082E2AtanUp : Rat := ((3769676549 : Rat) / 1099511627776)
def q11EdgeS004G010082E2AtanIndex : Nat := 1
theorem q11EdgeS004G010082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082E2AtanArgument = q11EdgeS004G010082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082E2AtanArgument = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (14529291459345070729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14529291459345070729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082E2AtanMagnitude = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14529291459345070729 : Int) * 57281789493750000000 = (14529291459345070729 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082E2AtanArgument = q11EdgeS004G010082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082E2AtanMagnitude = q11EdgeS004G010082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G010082E2AtanMagnitude = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (14529291459345070729 : Int) * 1 ≤ (1 : Int) * 57281789493750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42752498034404929271 rfl
  have hBridge6 : q11EdgeS004G010082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082E2AtanReduced = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14529291459345070729 : Int) * 57281789493750000000 = (14529291459345070729 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082E2AtanMagnitude = q11EdgeS004G010082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082E2AtanIndex_exact : atIdx q11EdgeS004G010082E2AtanReduced = q11EdgeS004G010082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G010082E2AtanReduced = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt12 : (1 : Int) * 57281789493750000000 ≤ (14529291459345070729 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58952542181010565832 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (14529291459345070729 : Int) * 8 < (3 : Int) * 57281789493750000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55611036806489434167 rfl
  have hBridge25 : q11EdgeS004G010082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082E2AtanIndex]
theorem q11EdgeS004G010082E2AtanRatio_exact : (q11EdgeS004G010082E2AtanReduced - (q11EdgeS004G010082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082E2AtanReduced * ((q11EdgeS004G010082E2AtanIndex : Rat) / 4)) = q11EdgeS004G010082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G010082E2AtanReduced = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14529291459345070729 : Int) * 4 - (1 : Int) * 57281789493750000000) * (57281789493750000000 : Int) = (208844085907570729 : Int) * 57281789493750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082E2AtanReduced - ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (208844085907570729) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229127157975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14529291459345070729 : Int) * (1 : Int) * (229127157975000000000 : Int) = (14529291459345070729 : Int) * 57281789493750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082E2AtanReduced * ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (14529291459345070729) (229127157975000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229127157975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229127157975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 229127157975000000000 + (14529291459345070729 : Int) * 1) * (229127157975000000000 : Int) = (243656449434345070729 : Int) * 1 * 229127157975000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082E2AtanReduced * ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (243656449434345070729) (229127157975000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (229127157975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243656449434345070729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243656449434345070729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (208844085907570729 : Int) * 229127157975000000000 * (243656449434345070729 : Int) = (835376343630282916 : Int) * 57281789493750000000 * (243656449434345070729 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082E2AtanReduced - ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082E2AtanReduced * ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (835376343630282916) (243656449434345070729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082E2AtanRatio = N3.frac (835376343630282916) (243656449434345070729) := rfl
  have hInt35 : (243656449434345070729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (243656449434345070729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (835376343630282916 : Int) * 243656449434345070729 = (835376343630282916 : Int) * 243656449434345070729 := rfl
  have hBridge38 : ((q11EdgeS004G010082E2AtanReduced - ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082E2AtanReduced * ((q11EdgeS004G010082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082E2AtanDown_exact : rdn q11EdgeS004G010082E2AtanRatio = q11EdgeS004G010082E2AtanDown := by
  have hBridge1 : q11EdgeS004G010082E2AtanRatio = N3.frac (835376343630282916) (243656449434345070729) := rfl
  have hInt2 : 0 < (243656449434345070729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3769676548 : Int) * 243656449434345070729 ≤ (835376343630282916 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188897019232051311324 rfl
  have hInt4 : (835376343630282916 : Int) * 1099511627776 < ((3769676548 : Int)+1) * 243656449434345070729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54759430202293759404 rfl
  have hBridge5 : (rdn q11EdgeS004G010082E2AtanRatio) = N3.frac (3769676548) 1099511627776 := root129_rdn_cert (3769676548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3769676548 : Int) * 274877906944 = (942419137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082E2AtanRatio) = q11EdgeS004G010082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082E2AtanUp_exact : rup q11EdgeS004G010082E2AtanRatio = q11EdgeS004G010082E2AtanUp := by
  have hBridge1 : q11EdgeS004G010082E2AtanRatio = N3.frac (835376343630282916) (243656449434345070729) := rfl
  have hInt2 : 0 < (243656449434345070729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3769676549 : Int)-1) * 243656449434345070729 < (835376343630282916 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188897019232051311323 rfl
  have hInt4 : (835376343630282916 : Int) * 1099511627776 ≤ (3769676549 : Int) * 243656449434345070729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54759430202293759405 rfl
  have hBridge5 : (rup q11EdgeS004G010082E2AtanRatio) = N3.frac (3769676549) 1099511627776 := root129_rup_cert (3769676549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082E2AtanUp = N3.frac (3769676549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3769676549 : Int) * 1099511627776 = (3769676549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082E2AtanRatio) = q11EdgeS004G010082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082E2AtanH0 : Rat := ((775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823 : Rat) / (315 * 2 ^ 380))
def q11EdgeS004G010082E2AtanH1 : Rat := ((3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993 : Rat) / (315 * 2 ^ 304))
def q11EdgeS004G010082E2AtanH2 : Rat := ((27175398071783093058656030197993220423163526813739205815426369258007023 : Rat) / (315 * 2 ^ 228))
def q11EdgeS004G010082E2AtanH3 : Rat := ((51380447192890057913738045064293504772945576989 : Rat) / (63 * 2 ^ 152))
def q11EdgeS004G010082E2AtanH4 : Rat := ((75557137054599045744325 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G010082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082E2AtanP1 : Rat := ((888153829783824769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G010082E2AtanP2 : Rat := ((788817225359675181319162270497903361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G010082E2AtanP3 : Rat := ((700591039702645893935651582527572088490653885920148609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G010082E2AtanP4 : Rat := ((622232615024136581988473079134683251005659707885743516122686696895096321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G010082E2AtanP5 : Rat := ((552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G010082E2AtanP6 : Rat := ((490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G010082E2AtanH6_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 6 0 = q11EdgeS004G010082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082E2AtanH5_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 5 1 = q11EdgeS004G010082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-888153829783824769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH6)) = q11EdgeS004G010082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E2AtanDown ^ 2) 5 0 q11EdgeS004G010082E2AtanH6 q11EdgeS004G010082E2AtanH5 q11EdgeS004G010082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2504145388f610ec : q11EdgeS004G010082E2AtanH4 = N3.frac (75557137054599045744325) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanH4_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 4 2 = q11EdgeS004G010082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH4 = N3.frac (75557137054599045744325) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2504145388f610ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-888153829783824769 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-80741257253074979 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH5) = N3.frac (-80741257253074979) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-80741257253074979 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75557137054599045744325 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH5)) = N3.frac (75557137054599045744325) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75557137054599045744325 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75557137054599045744325 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH5)) = q11EdgeS004G010082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E2AtanDown ^ 2) 4 1 q11EdgeS004G010082E2AtanH5 q11EdgeS004G010082E2AtanH4 q11EdgeS004G010082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e1ffe0f14e180629 : q11EdgeS004G010082E2AtanH3 = N3.frac (51380447192890057913738045064293504772945576989) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanH3_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 3 3 = q11EdgeS004G010082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH3 = N3.frac (51380447192890057913738045064293504772945576989) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e1ffe0f14e180629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E2AtanH4 = N3.frac (75557137054599045744325) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2504145388f610ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-888153829783824769 : Int) * (75557137054599045744325 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-67106360642543480035690841188590976185925 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH4) = N3.frac (-67106360642543480035690841188590976185925) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-67106360642543480035690841188590976185925 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51380447192890057913738045064293504772945576989 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH4)) = N3.frac (51380447192890057913738045064293504772945576989) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51380447192890057913738045064293504772945576989 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51380447192890057913738045064293504772945576989 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH4)) = q11EdgeS004G010082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E2AtanDown ^ 2) 3 2 q11EdgeS004G010082E2AtanH4 q11EdgeS004G010082E2AtanH3 q11EdgeS004G010082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff258af47b47ab88 : q11EdgeS004G010082E2AtanH2 = N3.frac (27175398071783093058656030197993220423163526813739205815426369258007023) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanH2_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 2 4 = q11EdgeS004G010082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH2 = N3.frac (27175398071783093058656030197993220423163526813739205815426369258007023) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff258af47b47ab88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E2AtanH3 = N3.frac (51380447192890057913738045064293504772945576989) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e1ffe0f14e180629
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-888153829783824769 : Int) * (51380447192890057913738045064293504772945576989 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-45633740950370873664201944513459172542952836338249105213974640541 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH3) = N3.frac (-45633740950370873664201944513459172542952836338249105213974640541) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-45633740950370873664201944513459172542952836338249105213974640541 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27175398071783093058656030197993220423163526813739205815426369258007023 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH3)) = N3.frac (27175398071783093058656030197993220423163526813739205815426369258007023) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27175398071783093058656030197993220423163526813739205815426369258007023 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27175398071783093058656030197993220423163526813739205815426369258007023 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH3)) = q11EdgeS004G010082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E2AtanDown ^ 2) 2 3 q11EdgeS004G010082E2AtanH3 q11EdgeS004G010082E2AtanH2 q11EdgeS004G010082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_885d996140654f5c : q11EdgeS004G010082E2AtanH1 = N3.frac (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanH1_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 1 5 = q11EdgeS004G010082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH1 = N3.frac (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_885d996140654f5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E2AtanH2 = N3.frac (27175398071783093058656030197993220423163526813739205815426369258007023) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff258af47b47ab88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-888153829783824769 : Int) * (27175398071783093058656030197993220423163526813739205815426369258007023 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-24135933873354121073607103149093873155272746894518879106394436148586856906507123203352687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH2) = N3.frac (-24135933873354121073607103149093873155272746894518879106394436148586856906507123203352687) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-24135933873354121073607103149093873155272746894518879106394436148586856906507123203352687 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH2)) = N3.frac (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH2)) = q11EdgeS004G010082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E2AtanDown ^ 2) 1 4 q11EdgeS004G010082E2AtanH2 q11EdgeS004G010082E2AtanH1 q11EdgeS004G010082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_15334f6ef3bd3ef0 : q11EdgeS004G010082E2AtanH0 = N3.frac (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanH0_exact : hsum (-q11EdgeS004G010082E2AtanDown ^ 2) 0 6 = q11EdgeS004G010082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge8 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (-888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E2AtanH0 = N3.frac (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15334f6ef3bd3ef0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E2AtanH1 = N3.frac (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_885d996140654f5c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-888153829783824769 : Int) * (3422196304308063270809915149424606216693311628611878382189609560479211996745499159264904238993 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-3039436753943257817241011469206537343080710892357464671165746498730483637755060489468475155480471829132809017617 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH1) = N3.frac (-3039436753943257817241011469206537343080710892357464671165746498730483637755060489468475155480471829132809017617) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-3039436753943257817241011469206537343080710892357464671165746498730483637755060489468475155480471829132809017617 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH1)) = N3.frac (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082E2AtanDown ^ 2)) * q11EdgeS004G010082E2AtanH1)) = q11EdgeS004G010082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E2AtanDown ^ 2) 0 5 q11EdgeS004G010082E2AtanH1 q11EdgeS004G010082E2AtanH0 q11EdgeS004G010082E2AtanH1_exact hBridge33
theorem q11EdgeS004G010082E2AtanP0_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_008ad7c89cadbc67 : q11EdgeS004G010082E2AtanP1 = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanP1_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP1 = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_008ad7c89cadbc67
  have hBridge2 : q11EdgeS004G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge10 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (888153829783824769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E2AtanP0 * (q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (888153829783824769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (888153829783824769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E2AtanP0 * (q11EdgeS004G010082E2AtanDown ^ 2)) = q11EdgeS004G010082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2AtanDown ^ 2) 0 q11EdgeS004G010082E2AtanP0 q11EdgeS004G010082E2AtanP1 q11EdgeS004G010082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_96f8c917adea3ca3 : q11EdgeS004G010082E2AtanP2 = N3.frac (788817225359675181319162270497903361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanP2_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP2 = N3.frac (788817225359675181319162270497903361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_96f8c917adea3ca3
  have hBridge2 : q11EdgeS004G010082E2AtanP1 = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_008ad7c89cadbc67
  have hBridge3 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge10 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (888153829783824769 : Int) * (888153829783824769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (788817225359675181319162270497903361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E2AtanP1 * (q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (788817225359675181319162270497903361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788817225359675181319162270497903361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (788817225359675181319162270497903361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E2AtanP1 * (q11EdgeS004G010082E2AtanDown ^ 2)) = q11EdgeS004G010082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2AtanDown ^ 2) 1 q11EdgeS004G010082E2AtanP1 q11EdgeS004G010082E2AtanP2 q11EdgeS004G010082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_689753aff3a5279f : q11EdgeS004G010082E2AtanP3 = N3.frac (700591039702645893935651582527572088490653885920148609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanP3_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP3 = N3.frac (700591039702645893935651582527572088490653885920148609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_689753aff3a5279f
  have hBridge2 : q11EdgeS004G010082E2AtanP2 = N3.frac (788817225359675181319162270497903361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_96f8c917adea3ca3
  have hBridge3 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge10 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788817225359675181319162270497903361 : Int) * (888153829783824769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (700591039702645893935651582527572088490653885920148609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E2AtanP2 * (q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (700591039702645893935651582527572088490653885920148609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (700591039702645893935651582527572088490653885920148609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (700591039702645893935651582527572088490653885920148609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E2AtanP2 * (q11EdgeS004G010082E2AtanDown ^ 2)) = q11EdgeS004G010082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2AtanDown ^ 2) 2 q11EdgeS004G010082E2AtanP2 q11EdgeS004G010082E2AtanP3 q11EdgeS004G010082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32e12dfeff9ff602 : q11EdgeS004G010082E2AtanP4 = N3.frac (622232615024136581988473079134683251005659707885743516122686696895096321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanP4_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP4 = N3.frac (622232615024136581988473079134683251005659707885743516122686696895096321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_32e12dfeff9ff602
  have hBridge2 : q11EdgeS004G010082E2AtanP3 = N3.frac (700591039702645893935651582527572088490653885920148609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_689753aff3a5279f
  have hBridge3 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge10 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (700591039702645893935651582527572088490653885920148609 : Int) * (888153829783824769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (622232615024136581988473079134683251005659707885743516122686696895096321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E2AtanP3 * (q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (622232615024136581988473079134683251005659707885743516122686696895096321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (622232615024136581988473079134683251005659707885743516122686696895096321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (622232615024136581988473079134683251005659707885743516122686696895096321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E2AtanP3 * (q11EdgeS004G010082E2AtanDown ^ 2)) = q11EdgeS004G010082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2AtanDown ^ 2) 3 q11EdgeS004G010082E2AtanP3 q11EdgeS004G010082E2AtanP4 q11EdgeS004G010082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cdc21c61c6184643 : q11EdgeS004G010082E2AtanP5 = N3.frac (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanP5_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP5 = N3.frac (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cdc21c61c6184643
  have hBridge2 : q11EdgeS004G010082E2AtanP4 = N3.frac (622232615024136581988473079134683251005659707885743516122686696895096321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_32e12dfeff9ff602
  have hBridge3 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge10 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (622232615024136581988473079134683251005659707885743516122686696895096321 : Int) * (888153829783824769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E2AtanP4 * (q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E2AtanP4 * (q11EdgeS004G010082E2AtanDown ^ 2)) = q11EdgeS004G010082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2AtanDown ^ 2) 4 q11EdgeS004G010082E2AtanP4 q11EdgeS004G010082E2AtanP5 q11EdgeS004G010082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_43facb605b30542e : q11EdgeS004G010082E2AtanP6 = N3.frac (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanP6_exact : (q11EdgeS004G010082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G010082E2AtanP6 = N3.frac (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_43facb605b30542e
  have hBridge2 : q11EdgeS004G010082E2AtanP5 = N3.frac (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cdc21c61c6184643
  have hBridge3 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (942419137 : Int) * (942419137 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (888153829783824769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E2AtanDown ^ 2) = (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanDown) := pow_two q11EdgeS004G010082E2AtanDown
  have hBridge10 : (q11EdgeS004G010082E2AtanDown ^ 2) = N3.frac (888153829783824769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (552638280050091168447594584898453407998306589337424836582437813532854884673135000040574849 : Int) * (888153829783824769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E2AtanP5 * (q11EdgeS004G010082E2AtanDown ^ 2)) = N3.frac (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E2AtanP5 * (q11EdgeS004G010082E2AtanDown ^ 2)) = q11EdgeS004G010082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E2AtanDown ^ 2) 5 q11EdgeS004G010082E2AtanP5 q11EdgeS004G010082E2AtanP6 q11EdgeS004G010082E2AtanP5_exact hBridge19
def q11EdgeS004G010082E2AtanSeries : QI := ⟨((718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213 : Rat) / (4095 * 2 ^ 494)), ((718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS004G010082E2AtanShifted : QI := ⟨((4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Rat) / (390529632568359375 * 2 ^ 494)), ((4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS004G010082E2AtanPositive : QI := ⟨((4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Rat) / (390529632568359375 * 2 ^ 494)), ((4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS004G010082E2AtanValue : QI := ⟨((136563275221 : Rat) / 549755813888), ((68281637611 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_144d64cd694cd829 : q11EdgeS004G010082E2AtanSeries.lo = N3.frac (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86dd5dacc37f6064 : q11EdgeS004G010082E2AtanSeries.hi = N3.frac (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanSeries_exact : atser q11EdgeS004G010082E2AtanRatio = q11EdgeS004G010082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082E2AtanRatio q11EdgeS004G010082E2AtanDown q11EdgeS004G010082E2AtanUp q11EdgeS004G010082E2AtanH0 q11EdgeS004G010082E2AtanP6 q11EdgeS004G010082E2AtanSeries
    q11EdgeS004G010082E2AtanDown_exact q11EdgeS004G010082E2AtanUp_exact q11EdgeS004G010082E2AtanH0_exact q11EdgeS004G010082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E2AtanDown = N3.frac (942419137) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G010082E2AtanUp = N3.frac (3769676549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082E2AtanH0 = N3.frac (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15334f6ef3bd3ef0
  have hBridge7 : q11EdgeS004G010082E2AtanP6 = N3.frac (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_43facb605b30542e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (942419137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942419137 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (942419137 : Int) * (775723957554762366233926360960108190250164286176396123810560860649588916892713578851728898417891296206551355750147823 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (731057102628983779426254821217575652082191640686580264771693917779362846462795852569627799404949780730789502432234298974088751 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanH0) = N3.frac (731057102628983779426254821217575652082191640686580264771693917779362846462795852569627799404949780730789502432234298974088751) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (942419137 : Int) * (490827804911634355256635134954602884605476353817499856388976303832685151773053317609393389413065392644634881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) = N3.frac (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) / (13 : Rat)) = N3.frac (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((731057102628983779426254821217575652082191640686580264771693917779362846462795852569627799404949780730789502432234298974088751 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanH0) - ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) / (13 : Rat))) = N3.frac (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((731057102628983779426254821217575652082191640686580264771693917779362846462795852569627799404949780730789502432234298974088751 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (462565516320426810340509497407795384687603610838594870155722984571448933126674927436431421144166023860722952232117697 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (718082468171932737520189537440564624657933320961808567398222701444060098145494782303550296973893306905733056362683509922639755781903006395448181683323 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanH0) + ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) / (13 : Rat))) = N3.frac (718082468171932737520189537440564624657933320961808567398222701444060098145494782303550296973893306905733056362683509922639755781903006395448181683323) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3769676549 : Int) * 274877906944 - (942419137 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G010082E2AtanUp - q11EdgeS004G010082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((718082468171932737520189537440564624657933320961808567398222701444060098145494782303550296973893306905733056362683509922639755781903006395448181683323 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanH0) + ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G010082E2AtanUp - q11EdgeS004G010082E2AtanDown)) = N3.frac (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082E2AtanSeries.lo = N3.frac (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_144d64cd694cd829
  have hBridge52 : q11EdgeS004G010082E2AtanSeries.hi = N3.frac (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86dd5dacc37f6064
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanH0) - ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) / (13 : Rat))) = q11EdgeS004G010082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanH0) + ((q11EdgeS004G010082E2AtanDown * q11EdgeS004G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G010082E2AtanUp - q11EdgeS004G010082E2AtanDown)) = q11EdgeS004G010082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e94f51357cbc1895 : q11EdgeS004G010082E2AtanShifted.lo = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_139e29a83742269c : q11EdgeS004G010082E2AtanShifted.hi = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanShifted_exact : atanS q11EdgeS004G010082E2AtanReduced = q11EdgeS004G010082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082E2AtanReduced q11EdgeS004G010082E2AtanRatio q11EdgeS004G010082E2AtanIndex q11EdgeS004G010082E2AtanSeries q11EdgeS004G010082E2AtanShifted
    q11EdgeS004G010082E2AtanIndex_exact q11EdgeS004G010082E2AtanRatio_exact q11EdgeS004G010082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082E2AtanSeries.lo = N3.frac (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_144d64cd694cd829
  have hBridge9 : q11EdgeS004G010082E2AtanSeries.hi = N3.frac (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86dd5dacc37f6064
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (718082468171932737520189537440273208382651452071294046414855790351706907870666467535352191493613294077863251158398558127318931186870750935541947534213 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082E2AtanSeries.lo) = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (718082468362422630383582191315731408229221549325210895207155018682633049546756726932309624719221457476796211624848151585209995694723754790275510727803 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082E2AtanSeries.hi) = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082E2AtanShifted.lo = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e94f51357cbc1895
  have hBridge21 : q11EdgeS004G010082E2AtanShifted.hi = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_139e29a83742269c
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082E2AtanSeries.lo) = q11EdgeS004G010082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082E2AtanSeries.hi) = q11EdgeS004G010082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_96c79cd8adb134e0 : q11EdgeS004G010082E2AtanPositive.lo = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_735acc0edd835c71 : q11EdgeS004G010082E2AtanPositive.hi = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E2AtanPositive_exact : atanP q11EdgeS004G010082E2AtanMagnitude = q11EdgeS004G010082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082E2AtanMagnitude q11EdgeS004G010082E2AtanReduced q11EdgeS004G010082E2AtanShifted q11EdgeS004G010082E2AtanPositive
    q11EdgeS004G010082E2AtanReduced_exact q11EdgeS004G010082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E2AtanMagnitude = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hInt5 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (14529291459345070729 : Int) * 1 ≤ (1 : Int) * 57281789493750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42752498034404929271 rfl
  have hBridge8 : q11EdgeS004G010082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082E2AtanShifted.lo = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e94f51357cbc1895
  have hBridge10 : q11EdgeS004G010082E2AtanShifted.hi = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_139e29a83742269c
  have hBridge11 : q11EdgeS004G010082E2AtanPositive.lo = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96c79cd8adb134e0
  have hBridge12 : q11EdgeS004G010082E2AtanPositive.hi = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_735acc0edd835c71
  have hInt13 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G010082E2AtanShifted.lo = q11EdgeS004G010082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G010082E2AtanShifted.hi = q11EdgeS004G010082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G010082E2AtanValue_exact : atanI q11EdgeS004G010082E2AtanArgument = q11EdgeS004G010082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082E2AtanArgument q11EdgeS004G010082E2AtanMagnitude q11EdgeS004G010082E2AtanPositive q11EdgeS004G010082E2AtanValue
    q11EdgeS004G010082E2AtanMagnitude_exact q11EdgeS004G010082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E2AtanArgument = N3.frac (14529291459345070729) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (14529291459345070729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14529291459345070729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082E2AtanPositive.lo = N3.frac (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96c79cd8adb134e0
  have hBridge10 : q11EdgeS004G010082E2AtanPositive.hi = N3.frac (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_735acc0edd835c71
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (273126550442 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14812535386383658838982976826198015622374038450860093367944800400333487601205759448807312314857831169841000979022461102790232044257905393151063980595417855701765062656 rfl
  have hInt13 : (4961762173842034610698367645723531653085200478620076186661601341413871113766152085737083232340428246013333571359765174714927925572364479898478803241159273235639755381 : Int) * 1099511627776 < ((273126550442 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5161777603528822703997711698806696912064257477597807980130586708519476883898834636181208766462480739376954150574664085892360862627540744863402067404582144298234937343 rfl
  have hBridge14 : (rdn q11EdgeS004G010082E2AtanPositive.lo) = N3.frac (273126550442) 1099511627776 := root129_rdn_cert (273126550442 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((273126550444 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14812535430307637617505482135629517611870405799947990012763014990317712389476068076537261683960412256824606369508038367265214576967467051156717679739934489845696561151 rfl
  have hInt17 : (4961762173860201142574195850663342177527379249283320784840705444517556453594193181628845923359893583799450307780757085751256584140489413779446356760617688399852281227 : Int) * 1099511627776 ≤ (273126550444 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5161777559604843925475206389375194922567890128509911335312372118535252095628526008451259397359899652393348760089086821417378329917979086857748368260065510154303438848 rfl
  have hBridge18 : (rup q11EdgeS004G010082E2AtanPositive.hi) = N3.frac (273126550444) 1099511627776 := root129_rup_cert (273126550444 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082E2AtanValue.lo = N3.frac (136563275221) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082E2AtanValue.hi = N3.frac (68281637611) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (273126550442 : Int) * 549755813888 = (136563275221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082E2AtanPositive.lo) = q11EdgeS004G010082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (273126550444 : Int) * 274877906944 = (68281637611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082E2AtanPositive.hi) = q11EdgeS004G010082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082E2 : EV := ⟨⟨((-73704873401 : Rat) / 1099511627776), ((-36852436699 : Rat) / 549755813888)⟩, ⟨((-207117460219 : Rat) / 549755813888), ((-828469840873 : Rat) / 2199023255552)⟩, ⟨((136563275221 : Rat) / 549755813888), ((68281637611 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G010082E2AtU_exact : edge q11EdgeS004G010082E2U q11EdgeS004G010082Y = q11EdgeS004G010082E2 := by
  refine q11Edge082_exact q11EdgeS004G010082E2U q11EdgeS004G010082Y q11EdgeS004G010082E2LogArgument q11EdgeS004G010082E2AtanArgument q11EdgeS004G010082E2LogValue q11EdgeS004G010082E2AtanValue q11EdgeS004G010082E2
    q11EdgeS004G010082E2LogArgument_exact q11EdgeS004G010082E2AtanArgument_exact q11EdgeS004G010082E2LogValue_exact q11EdgeS004G010082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E2U = N3.frac (14529291459345070729) (86133886866642605000) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (86133886866642605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86133886866642604999 rfl
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (14529291459345070729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14529291459345070729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082E2LogValue.lo = N3.frac (-207117460219) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G010082E2LogValue.hi = N3.frac (-828469840873) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-207117460219 : Int) * (549755813888 : Int) = (-207117460219 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) = N3.frac (-207117460219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-828469840873 : Int) * (2199023255552 : Int) = (-828469840873 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) = N3.frac (-828469840873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082E2AtanValue.lo = N3.frac (136563275221) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082E2AtanValue.hi = N3.frac (68281637611) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-207117460219 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-756873274107 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) - (1 : Rat)) = N3.frac (-756873274107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (47352605077708019429791498240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14529291459345070729 : Int) * (-756873274107 : Int) * (47352605077708019429791498240000 : Int) = (-10996832397289375764569719314003 : Int) * 86133886866642605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) - (1 : Rat))) = N3.frac (-10996832397289375764569719314003) (47352605077708019429791498240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (136563275221 : Int) * (591907563471350242872393728 : Int) = (97782359797329593867109375 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.lo) = N3.frac (97782359797329593867109375) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (47352605077708019429791498240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (47352605077708019429791498240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10996832397289375764569719314003 : Int) * 591907563471350242872393728 + (97782359797329593867109375 : Int) * 47352605077708019429791498240000) * (47352605077708019429791498240000 : Int) = (-3174243613503008255200969314003 : Int) * 47352605077708019429791498240000 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.lo)) = N3.frac (-3174243613503008255200969314003) (47352605077708019429791498240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-828469840873 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3027493096425 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3027493096425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7576416812433283108766639718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14529291459345070729 : Int) * (-3027493096425 : Int) * (7576416812433283108766639718400 : Int) = (-1759493183564556607356033681753 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1759493183564556607356033681753) (7576416812433283108766639718400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (68281637611 : Int) * (295953781735675121436196864 : Int) = (48891179899022808117890625 : Int) * 17226777373328521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.hi) = N3.frac (48891179899022808117890625) (295953781735675121436196864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7576416812433283108766639718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7576416812433283108766639718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1759493183564556607356033681753 : Int) * 295953781735675121436196864 + (48891179899022808117890625 : Int) * 7576416812433283108766639718400) * (7576416812433283108766639718400 : Int) = (-507878978149572719538033681753 : Int) * 7576416812433283108766639718400 * 295953781735675121436196864 := rfl
  have hBridge77 : ((q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.hi)) = N3.frac (-507878978149572719538033681753) (7576416812433283108766639718400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (47352605077708019429791498240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-73704873401 : Int) * 47352605077708019429791498240000 ≤ (-3174243613503008255200969314003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19754519166447197152849713692672 rfl
  have hInt80 : (-3174243613503008255200969314003 : Int) * 1099511627776 < ((-73704873401 : Int)+1) * 47352605077708019429791498240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27598085911260822276941784547327 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.lo))) = N3.frac (-73704873401) 1099511627776 := root129_rdn_cert (-73704873401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7576416812433283108766639718400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-73704873398 : Int)-1) * 7576416812433283108766639718400 < (-507878978149572719538033681753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2023407423795312761631670271 rfl
  have hInt84 : (-507878978149572719538033681753 : Int) * 1099511627776 ≤ (-73704873398 : Int) * 7576416812433283108766639718400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7574393405009487796005008048128 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.hi))) = N3.frac (-73704873398) 1099511627776 := root129_rup_cert (-73704873398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082E2.g.lo = N3.frac (-73704873401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-73704873401 : Int) * 1099511627776 = (-73704873401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.lo))) = q11EdgeS004G010082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082E2.g.hi = N3.frac (-36852436699) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-73704873398 : Int) * 549755813888 = (-36852436699 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E2AtanValue.hi))) = q11EdgeS004G010082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082E2.l.lo = N3.frac (-207117460219) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-207117460219 : Int) * 549755813888 = (-207117460219 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.lo) = q11EdgeS004G010082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082E2.l.hi = N3.frac (-828469840873) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-828469840873 : Int) * 2199023255552 = (-828469840873 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E2LogValue.hi) = q11EdgeS004G010082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082E2.a.lo = N3.frac (136563275221) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (136563275221 : Int) * 549755813888 = (136563275221 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082E2AtanValue.lo = q11EdgeS004G010082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082E2.a.hi = N3.frac (68281637611) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (68281637611 : Int) * 274877906944 = (68281637611 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G010082E2AtanValue.hi = q11EdgeS004G010082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082E2_exact : edge (q11EdgeS004G010082X - 2) q11EdgeS004G010082Y = q11EdgeS004G010082E2 := by
  rw [q11EdgeS004G010082E2U_exact]
  exact q11EdgeS004G010082E2AtU_exact

end Li2Lean.P0.Q11Data
end
