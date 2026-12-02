/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082F01U : Rat := ((19582499109854898213541 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082F01LogArgument : Rat := ((384455240353203811109557999425453593235758681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082F01AtanArgument : Rat := ((19582499109854898213541 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082F01U_exact : q11EdgeS002G032082X + frequencyEdge 1 = q11EdgeS002G032082F01U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 2 + (3 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (19582499109854898213541 : Int) * 5037412290602236045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G032082X + frequencyEdge 1) = N3.frac (19582499109854898213541) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082F01U = N3.frac (19582499109854898213541) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19582499109854898213541 : Int) * 5037412290602236045000 = (19582499109854898213541 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X + frequencyEdge 1) = q11EdgeS002G032082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082F01LogArgument_exact : q11EdgeS002G032082F01U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082F01LogArgument := by
  have hBridge1 : q11EdgeS002G032082F01U = N3.frac (19582499109854898213541) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19582499109854898213541 : Int) * (19582499109854898213541 : Int) * (25375522585510466609490674353897242025000000 : Int) = (383474271387467880891635499425453593235758681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082F01U * q11EdgeS002G032082F01U) = N3.frac (383474271387467880891635499425453593235758681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01U ^ 2) = (q11EdgeS002G032082F01U * q11EdgeS002G032082F01U) := pow_two q11EdgeS002G032082F01U
  have hBridge8 : (q11EdgeS002G032082F01U ^ 2) = N3.frac (383474271387467880891635499425453593235758681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383474271387467880891635499425453593235758681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (384455240353203811109557999425453593235758681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082F01U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (384455240353203811109557999425453593235758681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082F01LogArgument = N3.frac (384455240353203811109557999425453593235758681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384455240353203811109557999425453593235758681 : Int) * 25375522585510466609490674353897242025000000 = (384455240353203811109557999425453593235758681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082F01U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082F01AtanArgument_exact : q11EdgeS002G032082F01U / q11EdgeS002G032082Y = q11EdgeS002G032082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G032082F01U = N3.frac (19582499109854898213541) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19582499109854898213541 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (19582499109854898213541 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082F01U / q11EdgeS002G032082Y) = N3.frac (19582499109854898213541) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082F01AtanArgument = N3.frac (19582499109854898213541) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19582499109854898213541 : Int) * 990438774350000000000 = (19582499109854898213541 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082F01U / q11EdgeS002G032082Y) = q11EdgeS002G032082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082F01LogK : Int := 4
def q11EdgeS002G032082F01LogDown : Rat := ((1041143600351 : Rat) / 1099511627776)
def q11EdgeS002G032082F01LogUp : Rat := ((32535737511 : Rat) / 34359738368)
def q11EdgeS002G032082F01LogY : Rat := ((-58368027425 : Rat) / 2140655228127)
theorem q11EdgeS002G032082F01LogK_exact : logRed q11EdgeS002G032082F01LogArgument = q11EdgeS002G032082F01LogK := by
  have hBridge1 : q11EdgeS002G032082F01LogArgument = N3.frac (384455240353203811109557999425453593235758681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3813029383910763530382818797820886227488279 : Int) * 384455240353203811109557999425453593235758681 + (57769810388153300082541956187391415878074464 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082F01LogArgument.num = (384455240353203811109557999425453593235758681 : Int) ∧ q11EdgeS002G032082F01LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (-3813029383910763530382818797820886227488279) (57769810388153300082541956187391415878074464) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384455240353203811109557999425453593235758681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384455240353203811109557999425453593235758681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384455240353203811109557999425453593235758681 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406008361368167465751850789662355872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384455240353203811109557999425453593235758681 : Int) * 1 * (406008361368167465751850789662355872400000000 : Int) = (384455240353203811109557999425453593235758681 : Int) * 25375522585510466609490674353897242025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082F01LogArgument / pow2z (4 : Int)) = N3.frac (384455240353203811109557999425453593235758681) (406008361368167465751850789662355872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (406008361368167465751850789662355872400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406008361368167465751850789662355872399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384455240353203811109557999425453593235758681 : Int) * 3 ≤ (4 : Int) * 406008361368167465751850789662355872400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470667724413058429678729160373062709892723957 rfl
  have hBridge42 : (q11EdgeS002G032082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (406008361368167465751850789662355872400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406008361368167465751850789662355872399999999 rfl
  have hInt45 : (2 : Int) * 406008361368167465751850789662355872400000000 ≤ (384455240353203811109557999425453593235758681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341348998323276501824972418951649034907276043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G032082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384455240353203811109557999425453593235758681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G032082F01LogDown_exact : rdn (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK) = q11EdgeS002G032082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogArgument = N3.frac (384455240353203811109557999425453593235758681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406008361368167465751850789662355872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384455240353203811109557999425453593235758681 : Int) * 1 * (406008361368167465751850789662355872400000000 : Int) = (384455240353203811109557999425453593235758681 : Int) * 25375522585510466609490674353897242025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK) = N3.frac (384455240353203811109557999425453593235758681) (406008361368167465751850789662355872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406008361368167465751850789662355872400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041143600351 : Int) * 406008361368167465751850789662355872400000000 ≤ (384455240353203811109557999425453593235758681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300707993771530329354948422633659064232723456 rfl
  have hInt18 : (384455240353203811109557999425453593235758681 : Int) * 1099511627776 < ((1041143600351 : Int)+1) * 406008361368167465751850789662355872400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105300367596637136396902367028696808167276543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK)) = N3.frac (1041143600351) 1099511627776 := root129_rdn_cert (1041143600351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F01LogDown = N3.frac (1041143600351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041143600351 : Int) * 1099511627776 = (1041143600351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK)) = q11EdgeS002G032082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F01LogUp_exact : rup (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK) = q11EdgeS002G032082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogArgument = N3.frac (384455240353203811109557999425453593235758681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406008361368167465751850789662355872400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384455240353203811109557999425453593235758681 : Int) * 1 * (406008361368167465751850789662355872400000000 : Int) = (384455240353203811109557999425453593235758681 : Int) * 25375522585510466609490674353897242025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK) = N3.frac (384455240353203811109557999425453593235758681) (406008361368167465751850789662355872400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406008361368167465751850789662355872400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041143600352 : Int)-1) * 406008361368167465751850789662355872400000000 < (384455240353203811109557999425453593235758681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300707993771530329354948422633659064232723455 rfl
  have hInt18 : (384455240353203811109557999425453593235758681 : Int) * 1099511627776 ≤ (1041143600352 : Int) * 406008361368167465751850789662355872400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105300367596637136396902367028696808167276544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK)) = N3.frac (1041143600352) 1099511627776 := root129_rup_cert (1041143600352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F01LogUp = N3.frac (32535737511) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041143600352 : Int) * 34359738368 = (32535737511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082F01LogArgument / pow2z q11EdgeS002G032082F01LogK)) = q11EdgeS002G032082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F01LogY_exact : logCoordinate q11EdgeS002G032082F01LogDown = q11EdgeS002G032082F01LogY := by
  have hBridge1 : q11EdgeS002G032082F01LogDown = N3.frac (1041143600351) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041143600351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-58368027425 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082F01LogDown - (1 : Rat)) = N3.frac (-58368027425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041143600351 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2140655228127 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082F01LogDown + (1 : Rat)) = N3.frac (2140655228127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58368027425 : Int) * 1099511627776 * (2140655228127 : Int) = (-58368027425 : Int) * 1099511627776 * (2140655228127 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082F01LogDown - (1 : Rat)) / (q11EdgeS002G032082F01LogDown + (1 : Rat))) = N3.frac (-58368027425) (2140655228127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082F01LogDown = ((q11EdgeS002G032082F01LogDown - (1 : Rat)) / (q11EdgeS002G032082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082F01LogDown = N3.frac (-58368027425) (2140655228127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt23 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58368027425 : Int) * 2140655228127 = (-58368027425 : Int) * 2140655228127 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082F01LogDown = q11EdgeS002G032082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082F01LogH0 : Rat := ((155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348 : Rat) / 155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973)
def q11EdgeS002G032082F01LogH1 : Rat := ((11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279 : Rat) / 33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837)
def q11EdgeS002G032082F01LogH2 : Rat := ((7413132813741494932835298088805197549926400327267903939027809310194861304928 : Rat) / 37045979729565091706909749594723165047372717901958571141476941601543300915265)
def q11EdgeS002G032082F01LogH3 : Rat := ((231116417784570772394946276823065509439447585914551 : Rat) / 1616879402859552345191735957370822139784954530929357)
def q11EdgeS002G032082F01LogH4 : Rat := ((5604123811379045833376116 : Rat) / 50406452862782042531209419)
def q11EdgeS002G032082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F01LogP1 : Rat := ((3406826625485552130625 : Rat) / 4582404805707458411928129)
def q11EdgeS002G032082F01LogP2 : Rat := ((11606467656117274478113216652804477062890625 : Rat) / 20998433803370809677814752693127560256947461440641)
def q11EdgeS002G032082F01LogP3 : Rat := ((39541223038697219913926978694883480652799025432316110090087890625 : Rat) / 96223323972896342095869479466813415707461604940152132835005043120891690689)
def q11EdgeS002G032082F01LogP4 : Rat := ((134710091452496419210204411277008216776597756433949191939927223354092126611480712890625 : Rat) / 440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881)
def q11EdgeS002G032082F01LogP5 : Rat := ((458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625 : Rat) / 2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649)
def q11EdgeS002G032082F01LogP6 : Rat := ((1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625 : Rat) / 9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721)
theorem q11EdgeS002G032082F01LogH6_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 6 0 = q11EdgeS002G032082F01LogH6 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082F01LogH5_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 5 1 = q11EdgeS002G032082F01LogH5 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3406826625485552130625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4582404805707458411928129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH6)) = q11EdgeS002G032082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 5 0 q11EdgeS002G032082F01LogH6 q11EdgeS002G032082F01LogH5 q11EdgeS002G032082F01LogH6_exact hBridge32
theorem q11EdgeS002G032082F01LogH4_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 4 2 = q11EdgeS002G032082F01LogH4 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH4 = N3.frac (5604123811379045833376116) (50406452862782042531209419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50406452862782042531209419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3406826625485552130625 : Int) * (1 : Int) * (50406452862782042531209419 : Int) = (3406826625485552130625 : Int) * 4582404805707458411928129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH5) = N3.frac (3406826625485552130625) (50406452862782042531209419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50406452862782042531209419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50406452862782042531209419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50406452862782042531209419 + (3406826625485552130625 : Int) * 9) * (50406452862782042531209419 : Int) = (5604123811379045833376116 : Int) * 9 * 50406452862782042531209419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH5)) = N3.frac (5604123811379045833376116) (50406452862782042531209419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50406452862782042531209419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50406452862782042531209419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5604123811379045833376116 : Int) * 50406452862782042531209419 = (5604123811379045833376116 : Int) * 50406452862782042531209419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH5)) = q11EdgeS002G032082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 4 1 q11EdgeS002G032082F01LogH5 q11EdgeS002G032082F01LogH4 q11EdgeS002G032082F01LogH5_exact hBridge32
theorem q11EdgeS002G032082F01LogH3_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 3 3 = q11EdgeS002G032082F01LogH3 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH3 = N3.frac (231116417784570772394946276823065509439447585914551) (1616879402859552345191735957370822139784954530929357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F01LogH4 = N3.frac (5604123811379045833376116) (50406452862782042531209419) := rfl
  have hInt19 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50406452862782042531209419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230982771837078906455962279624403162826422075847051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3406826625485552130625 : Int) * (5604123811379045833376116 : Int) * (230982771837078906455962279624403162826422075847051 : Int) = (19092278213123705569142456951763801860787152500 : Int) * 4582404805707458411928129 * 50406452862782042531209419 := rfl
  have hBridge23 : ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH4) = N3.frac (19092278213123705569142456951763801860787152500) (230982771837078906455962279624403162826422075847051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230982771837078906455962279624403162826422075847051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1616879402859552345191735957370822139784954530929357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230982771837078906455962279624403162826422075847051 + (19092278213123705569142456951763801860787152500 : Int) * 7) * (1616879402859552345191735957370822139784954530929357 : Int) = (231116417784570772394946276823065509439447585914551 : Int) * 7 * 230982771837078906455962279624403162826422075847051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH4)) = N3.frac (231116417784570772394946276823065509439447585914551) (1616879402859552345191735957370822139784954530929357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1616879402859552345191735957370822139784954530929357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1616879402859552345191735957370822139784954530929357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231116417784570772394946276823065509439447585914551 : Int) * 1616879402859552345191735957370822139784954530929357 = (231116417784570772394946276823065509439447585914551 : Int) * 1616879402859552345191735957370822139784954530929357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH4)) = q11EdgeS002G032082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 3 2 q11EdgeS002G032082F01LogH4 q11EdgeS002G032082F01LogH3 q11EdgeS002G032082F01LogH4_exact hBridge32
theorem q11EdgeS002G032082F01LogH2_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 2 4 = q11EdgeS002G032082F01LogH2 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH2 = N3.frac (7413132813741494932835298088805197549926400327267903939027809310194861304928) (37045979729565091706909749594723165047372717901958571141476941601543300915265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F01LogH3 = N3.frac (231116417784570772394946276823065509439447585914551) (1616879402859552345191735957370822139784954530929357) := rfl
  have hInt19 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1616879402859552345191735957370822139784954530929357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7409195945913018341381949918944633009474543580391714228295388320308660183053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3406826625485552130625 : Int) * (231116417784570772394946276823065509439447585914551 : Int) * (7409195945913018341381949918944633009474543580391714228295388320308660183053 : Int) = (787373565695318290669633972112908090371349375237942146484197977240224375 : Int) * 4582404805707458411928129 * 1616879402859552345191735957370822139784954530929357 := rfl
  have hBridge23 : ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH3) = N3.frac (787373565695318290669633972112908090371349375237942146484197977240224375) (7409195945913018341381949918944633009474543580391714228295388320308660183053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7409195945913018341381949918944633009474543580391714228295388320308660183053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37045979729565091706909749594723165047372717901958571141476941601543300915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7409195945913018341381949918944633009474543580391714228295388320308660183053 + (787373565695318290669633972112908090371349375237942146484197977240224375 : Int) * 5) * (37045979729565091706909749594723165047372717901958571141476941601543300915265 : Int) = (7413132813741494932835298088805197549926400327267903939027809310194861304928 : Int) * 5 * 7409195945913018341381949918944633009474543580391714228295388320308660183053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH3)) = N3.frac (7413132813741494932835298088805197549926400327267903939027809310194861304928) (37045979729565091706909749594723165047372717901958571141476941601543300915265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37045979729565091706909749594723165047372717901958571141476941601543300915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37045979729565091706909749594723165047372717901958571141476941601543300915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7413132813741494932835298088805197549926400327267903939027809310194861304928 : Int) * 37045979729565091706909749594723165047372717901958571141476941601543300915265 = (7413132813741494932835298088805197549926400327267903939027809310194861304928 : Int) * 37045979729565091706909749594723165047372717901958571141476941601543300915265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH3)) = q11EdgeS002G032082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 2 3 q11EdgeS002G032082F01LogH3 q11EdgeS002G032082F01LogH2 q11EdgeS002G032082F01LogH3_exact hBridge32
theorem q11EdgeS002G032082F01LogH1_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 1 5 = q11EdgeS002G032082F01LogH1 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH1 = N3.frac (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279) (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F01LogH2 = N3.frac (7413132813741494932835298088805197549926400327267903939027809310194861304928) (37045979729565091706909749594723165047372717901958571141476941601543300915265) := rfl
  have hInt19 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37045979729565091706909749594723165047372717901958571141476941601543300915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3406826625485552130625 : Int) * (7413132813741494932835298088805197549926400327267903939027809310194861304928 : Int) * (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) = (5051051649623030647360832882272796342140076311257160427652789083233504066700456109706831642444000 : Int) * 4582404805707458411928129 * 37045979729565091706909749594723165047372717901958571141476941601543300915265 := rfl
  have hBridge23 : ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH2) = N3.frac (5051051649623030647360832882272796342140076311257160427652789083233504066700456109706831642444000) (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 + (5051051649623030647360832882272796342140076311257160427652789083233504066700456109706831642444000 : Int) * 3) * (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) = (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279 : Int) * 3 * 33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH2)) = N3.frac (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279) (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279 : Int) * 33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 = (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279 : Int) * 33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH2)) = q11EdgeS002G032082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 1 4 q11EdgeS002G032082F01LogH2 q11EdgeS002G032082F01LogH1 q11EdgeS002G032082F01LogH2_exact hBridge32
theorem q11EdgeS002G032082F01LogH0_exact : hsum (q11EdgeS002G032082F01LogY ^ 2) 0 6 = q11EdgeS002G032082F01LogH0 := by
  have hBridge1 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt2 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge6 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge8 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F01LogH0 = N3.frac (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348) (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F01LogH1 = N3.frac (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279) (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837) := rfl
  have hInt19 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3406826625485552130625 : Int) * (11322362754642967483034605223860099618170271973027946126665128109938104004280480788991840490249043279 : Int) * (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) = (38573326895923601349437565845570718761385842797730213253927822678443028903470881555889640657127862719455070875986286319375 : Int) * 4582404805707458411928129 * 33951935108980033357161733172933480465484395690150066898712425962564611500641340998646400975819797837 := rfl
  have hBridge23 : ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH1) = N3.frac (38573326895923601349437565845570718761385842797730213253927822678443028903470881555889640657127862719455070875986286319375) (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 + (38573326895923601349437565845570718761385842797730213253927822678443028903470881555889640657127862719455070875986286319375 : Int) * 1) * (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) = (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348 : Int) * 1 * 155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH1)) = N3.frac (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348) (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348 : Int) * 155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 = (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348 : Int) * 155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F01LogY ^ 2) * q11EdgeS002G032082F01LogH1)) = q11EdgeS002G032082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 0 5 q11EdgeS002G032082F01LogH1 q11EdgeS002G032082F01LogH0 q11EdgeS002G032082F01LogH1_exact hBridge32
theorem q11EdgeS002G032082F01LogP0_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F01LogP0 := by
  have hBridge1 : q11EdgeS002G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082F01LogP1_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F01LogP1 := by
  have hBridge1 : q11EdgeS002G032082F01LogP1 = N3.frac (3406826625485552130625) (4582404805707458411928129) := rfl
  have hBridge2 : q11EdgeS002G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt4 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge8 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge10 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3406826625485552130625 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 1 * 4582404805707458411928129 := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogP0 * (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3406826625485552130625 : Int) * 4582404805707458411928129 = (3406826625485552130625 : Int) * 4582404805707458411928129 := rfl
  have hBridge19 : (q11EdgeS002G032082F01LogP0 * (q11EdgeS002G032082F01LogY ^ 2)) = q11EdgeS002G032082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 0 q11EdgeS002G032082F01LogP0 q11EdgeS002G032082F01LogP1 q11EdgeS002G032082F01LogP0_exact hBridge19
theorem q11EdgeS002G032082F01LogP2_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F01LogP2 := by
  have hBridge1 : q11EdgeS002G032082F01LogP2 = N3.frac (11606467656117274478113216652804477062890625) (20998433803370809677814752693127560256947461440641) := rfl
  have hBridge2 : q11EdgeS002G032082F01LogP1 = N3.frac (3406826625485552130625) (4582404805707458411928129) := rfl
  have hBridge3 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt4 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge8 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge10 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge9.trans hBridge8
  have hInt11 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20998433803370809677814752693127560256947461440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3406826625485552130625 : Int) * (3406826625485552130625 : Int) * (20998433803370809677814752693127560256947461440641 : Int) = (11606467656117274478113216652804477062890625 : Int) * 4582404805707458411928129 * 4582404805707458411928129 := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogP1 * (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (11606467656117274478113216652804477062890625) (20998433803370809677814752693127560256947461440641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20998433803370809677814752693127560256947461440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20998433803370809677814752693127560256947461440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11606467656117274478113216652804477062890625 : Int) * 20998433803370809677814752693127560256947461440641 = (11606467656117274478113216652804477062890625 : Int) * 20998433803370809677814752693127560256947461440641 := rfl
  have hBridge19 : (q11EdgeS002G032082F01LogP1 * (q11EdgeS002G032082F01LogY ^ 2)) = q11EdgeS002G032082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 1 q11EdgeS002G032082F01LogP1 q11EdgeS002G032082F01LogP2 q11EdgeS002G032082F01LogP1_exact hBridge19
theorem q11EdgeS002G032082F01LogP3_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F01LogP3 := by
  have hBridge1 : q11EdgeS002G032082F01LogP3 = N3.frac (39541223038697219913926978694883480652799025432316110090087890625) (96223323972896342095869479466813415707461604940152132835005043120891690689) := rfl
  have hBridge2 : q11EdgeS002G032082F01LogP2 = N3.frac (11606467656117274478113216652804477062890625) (20998433803370809677814752693127560256947461440641) := rfl
  have hBridge3 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt4 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge8 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge10 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge9.trans hBridge8
  have hInt11 : (20998433803370809677814752693127560256947461440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96223323972896342095869479466813415707461604940152132835005043120891690689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11606467656117274478113216652804477062890625 : Int) * (3406826625485552130625 : Int) * (96223323972896342095869479466813415707461604940152132835005043120891690689 : Int) = (39541223038697219913926978694883480652799025432316110090087890625 : Int) * 20998433803370809677814752693127560256947461440641 * 4582404805707458411928129 := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogP2 * (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (39541223038697219913926978694883480652799025432316110090087890625) (96223323972896342095869479466813415707461604940152132835005043120891690689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96223323972896342095869479466813415707461604940152132835005043120891690689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96223323972896342095869479466813415707461604940152132835005043120891690689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39541223038697219913926978694883480652799025432316110090087890625 : Int) * 96223323972896342095869479466813415707461604940152132835005043120891690689 = (39541223038697219913926978694883480652799025432316110090087890625 : Int) * 96223323972896342095869479466813415707461604940152132835005043120891690689 := rfl
  have hBridge19 : (q11EdgeS002G032082F01LogP2 * (q11EdgeS002G032082F01LogY ^ 2)) = q11EdgeS002G032082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 2 q11EdgeS002G032082F01LogP2 q11EdgeS002G032082F01LogP3 q11EdgeS002G032082F01LogP2_exact hBridge19
theorem q11EdgeS002G032082F01LogP4_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F01LogP4 := by
  have hBridge1 : q11EdgeS002G032082F01LogP4 = N3.frac (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625) (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881) := rfl
  have hBridge2 : q11EdgeS002G032082F01LogP3 = N3.frac (39541223038697219913926978694883480652799025432316110090087890625) (96223323972896342095869479466813415707461604940152132835005043120891690689) := rfl
  have hBridge3 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt4 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge8 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge10 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge9.trans hBridge8
  have hInt11 : (96223323972896342095869479466813415707461604940152132835005043120891690689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39541223038697219913926978694883480652799025432316110090087890625 : Int) * (3406826625485552130625 : Int) * (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 : Int) = (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625 : Int) * 96223323972896342095869479466813415707461604940152132835005043120891690689 * 4582404805707458411928129 := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogP3 * (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625) (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625 : Int) * 440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 = (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625 : Int) * 440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 := rfl
  have hBridge19 : (q11EdgeS002G032082F01LogP3 * (q11EdgeS002G032082F01LogY ^ 2)) = q11EdgeS002G032082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 3 q11EdgeS002G032082F01LogP3 q11EdgeS002G032082F01LogP4 q11EdgeS002G032082F01LogP3_exact hBridge19
theorem q11EdgeS002G032082F01LogP5_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F01LogP5 := by
  have hBridge1 : q11EdgeS002G032082F01LogP5 = N3.frac (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625) (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649) := rfl
  have hBridge2 : q11EdgeS002G032082F01LogP4 = N3.frac (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625) (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881) := rfl
  have hBridge3 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt4 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge8 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge10 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge9.trans hBridge8
  have hInt11 : (440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134710091452496419210204411277008216776597756433949191939927223354092126611480712890625 : Int) * (3406826625485552130625 : Int) * (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 : Int) = (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625 : Int) * 440934222194545887755347184064071174876420723248702167515745791721618331177160272709693519166490881 * 4582404805707458411928129 := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogP4 * (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625) (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625 : Int) * 2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 = (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625 : Int) * 2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 := rfl
  have hBridge19 : (q11EdgeS002G032082F01LogP4 * (q11EdgeS002G032082F01LogY ^ 2)) = q11EdgeS002G032082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 4 q11EdgeS002G032082F01LogP4 q11EdgeS002G032082F01LogP5 q11EdgeS002G032082F01LogP4_exact hBridge19
theorem q11EdgeS002G032082F01LogP6_exact : (q11EdgeS002G032082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F01LogP6 := by
  have hBridge1 : q11EdgeS002G032082F01LogP6 = N3.frac (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625) (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721) := rfl
  have hBridge2 : q11EdgeS002G032082F01LogP5 = N3.frac (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625) (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649) := rfl
  have hBridge3 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hInt4 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge8 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge10 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge9.trans hBridge8
  have hInt11 : (2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458933926281958495603934097353659774895610030265952071273278297314471599949883214238503684620761871337890625 : Int) * (3406826625485552130625 : Int) * (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 : Int) = (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625 : Int) * 2020539098785167345441611806027603135463480545583606064141943511834713092487835224767869418426540436199382024368726105891649 * 4582404805707458411928129 := rfl
  have hBridge15 : (q11EdgeS002G032082F01LogP5 * (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625) (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625 : Int) * 9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 = (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625 : Int) * 9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 := rfl
  have hBridge19 : (q11EdgeS002G032082F01LogP5 * (q11EdgeS002G032082F01LogY ^ 2)) = q11EdgeS002G032082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01LogY ^ 2) 5 q11EdgeS002G032082F01LogP5 q11EdgeS002G032082F01LogP6 q11EdgeS002G032082F01LogP5_exact hBridge19
def q11EdgeS002G032082F01LogPositive : QI := ⟨((2988519158179 : Rat) / 1099511627776), ((2988519158181 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082F01LogPositive_exact : logPos q11EdgeS002G032082F01LogArgument q11EdgeS002G032082F01LogK = q11EdgeS002G032082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082F01LogArgument q11EdgeS002G032082F01LogK q11EdgeS002G032082F01LogDown q11EdgeS002G032082F01LogUp q11EdgeS002G032082F01LogY q11EdgeS002G032082F01LogH0 q11EdgeS002G032082F01LogP6 q11EdgeS002G032082F01LogPositive
    q11EdgeS002G032082F01LogDown_exact q11EdgeS002G032082F01LogUp_exact q11EdgeS002G032082F01LogY_exact q11EdgeS002G032082F01LogH0_exact q11EdgeS002G032082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01LogDown = N3.frac (1041143600351) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082F01LogUp = N3.frac (32535737511) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G032082F01LogY = N3.frac (-58368027425) (2140655228127) := rfl
  have hBridge7 : q11EdgeS002G032082F01LogH0 = N3.frac (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348) (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973) := rfl
  have hBridge8 : q11EdgeS002G032082F01LogP6 = N3.frac (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625) (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041143600351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041143600350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2140655228127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140655228126 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58368027425 : Int) * 1 < (0 : Int) * 2140655228127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58368027424 rfl
  have hBridge16 : q11EdgeS002G032082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082F01LogY) = N3.frac (58368027425) (2140655228127) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58368027425) (2140655228127))
  have hInt18 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58368027425 : Int) * (155620083933353809200353546629971012149449387852735397152183578233951351150466783188681834859500741450071870947267896439976348 : Int) * (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) = (-9083237326902797007634453129394164364094070068837921522246917992993905530066250502708510286678660298765629231671193308230599346415343900 : Int) * 2140655228127 * 155581510606457885599004109064125441430688002009937666938929650411272908121563312307125945218843613587352415876391910153656973 := rfl
  have hBridge22 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0) = N3.frac (-9083237326902797007634453129394164364094070068837921522246917992993905530066250502708510286678660298765629231671193308230599346415343900) (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9083237326902797007634453129394164364094070068837921522246917992993905530066250502708510286678660298765629231671193308230599346415343900 : Int) * (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) = (-18166474653805594015268906258788328728188140137675843044493835985987811060132501005417020573357320597531258463342386616461198692830687800 : Int) * 1 * 333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) = N3.frac (-18166474653805594015268906258788328728188140137675843044493835985987811060132501005417020573357320597531258463342386616461198692830687800) (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19820172793582473958753989405056611144418756036614464371712254916063621339089221098820269678705489364205797484315501794123270164410321727317065328735517311817567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58368027425 : Int) * (1563508319395999805690729769648100059408026524569022684542455917926479978405224700910031890820043372038274124326765537261962890625 : Int) * (19820172793582473958753989405056611144418756036614464371712254916063621339089221098820269678705489364205797484315501794123270164410321727317065328735517311817567 : Int) = (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * 2140655228127 * 9258928076392967888545984240677205935309425214376542923373755899749753788853009246772520205372081196310956419173545834017989674837090131644849294721 := rfl
  have hBridge32 : ((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) = N3.frac (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625) (19820172793582473958753989405056611144418756036614464371712254916063621339089221098820269678705489364205797484315501794123270164410321727317065328735517311817567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2140655228127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58368027425 : Int) * (-58368027425 : Int) * (4582404805707458411928129 : Int) = (3406826625485552130625 : Int) * 2140655228127 * 2140655228127 := rfl
  have hBridge37 : (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) = N3.frac (3406826625485552130625) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082F01LogY ^ 2) = (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogY) := pow_two q11EdgeS002G032082F01LogY
  have hBridge39 : (q11EdgeS002G032082F01LogY ^ 2) = N3.frac (3406826625485552130625) (4582404805707458411928129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4582404805707458411928129 - (3406826625485552130625 : Int) * 1) * (4582404805707458411928129 : Int) = (4578997979081972859797504 : Int) * 1 * 4582404805707458411928129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2)) = N3.frac (4578997979081972859797504) (4582404805707458411928129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19820172793582473958753989405056611144418756036614464371712254916063621339089221098820269678705489364205797484315501794123270164410321727317065328735517311817567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4582404805707458411928129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19805437322741748791579384194067517966824277083923420889232073314419920720744415300677056386908396100673757821254334924605511762773027194392274124571034823688192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4578997979081972859797504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * 4582404805707458411928129 * (19805437322741748791579384194067517966824277083923420889232073314419920720744415300677056386908396100673757821254334924605511762773027194392274124571034823688192 : Int) = (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * 19820172793582473958753989405056611144418756036614464371712254916063621339089221098820269678705489364205797484315501794123270164410321727317065328735517311817567 * (4578997979081972859797504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))) = N3.frac (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625) (19805437322741748791579384194067517966824277083923420889232073314419920720744415300677056386908396100673757821254334924605511762773027194392274124571034823688192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19805437322741748791579384194067517966824277083923420889232073314419920720744415300677056386908396100673757821254334924605511762773027194392274124571034823688192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * (9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 : Int) = (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * 1 * 19805437322741748791579384194067517966824277083923420889232073314419920720744415300677056386908396100673757821254334924605511762773027194392274124571034823688192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2)))) = N3.frac (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625) (9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G032082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G032082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((32535737511 : Int) * 1099511627776 - (1041143600351 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G032082F01LogUp - q11EdgeS002G032082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041143600351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041143600351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041143600351 : Int) = (1 : Int) * 1099511627776 * (1041143600351 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082F01LogUp - q11EdgeS002G032082F01LogDown) / q11EdgeS002G032082F01LogDown) = N3.frac (1) (1041143600351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (762509336925557328475806291471599441722734667731051704235434822605166947748659989076066670895973249875939676118291894597312202866761546984102553795984840711995392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18166474653805594015268906258788328728188140137675843044493835985987811060132501005417020573357320597531258463342386616461198692830687800 : Int) * 9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 - (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * 333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571) * (762509336925557328475806291471599441722734667731051704235434822605166947748659989076066670895973249875939676118291894597312202866761546984102553795984840711995392 : Int) = (-41592125363409848774338001465093379251501551852695791293174419771612815050467774956737802881291211362379680250430393143336182503741297732101046566633417726703725 : Int) * 333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 * 9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) = N3.frac (-41592125363409848774338001465093379251501551852695791293174419771612815050467774956737802881291211362379680250430393143336182503741297732101046566633417726703725) (762509336925557328475806291471599441722734667731051704235434822605166947748659989076066670895973249875939676118291894597312202866761546984102553795984840711995392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (762509336925557328475806291471599441722734667731051704235434822605166947748659989076066670895973249875939676118291894597312202866761546984102553795984840711995392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (363592785322931923139479776130485268460624059548879482381551181128104661821680063760789237449633240640611494120737025545745946343785069934893872163765354496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41592125363409848774338001465093379251501551852695791293174419771612815050467774956737802881291211362379680250430393143336182503741297732101046566633417726703725 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 762509336925557328475806291471599441722734667731051704235434822605166947748659989076066670895973249875939676118291894597312202866761546984102553795984840711995392) * (363592785322931923139479776130485268460624059548879482381551181128104661821680063760789237449633240640611494120737025545745946343785069934893872163765354496000000000000000000000 : Int) = (988260585212194436198972760357057794920792630245518994231698093960960847201844766707967485110349885273961765880656955106418349808814029011195368201442186157122586083439404214703 : Int) * 762509336925557328475806291471599441722734667731051704235434822605166947748659989076066670895973249875939676118291894597312202866761546984102553795984840711995392 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogK : Rat) * L2.lo)) = N3.frac (988260585212194436198972760357057794920792630245518994231698093960960847201844766707967485110349885273961765880656955106418349808814029011195368201442186157122586083439404214703) (363592785322931923139479776130485268460624059548879482381551181128104661821680063760789237449633240640611494120737025545745946343785069934893872163765354496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18166474653805594015268906258788328728188140137675843044493835985987811060132501005417020573357320597531258463342386616461198692830687800 : Int) * 9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 + (91258896465721376093851186263084236866671821451172152356821190594386332513269563106004163861008897278819462238372510540451109409332275390625 : Int) * 333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571) * (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 : Int) = (-13864041787803282920094710469790762444349489722726939605235653089377434529172437201734102558082566214685013005278340987465995106343977036290525239198749105515825 : Int) * 333046374079610375216354209132675835297554002201144950942204596578347766507419823354684436950164180582970922649822301063633855160619279571 * 9902718661370874395789692097033758983412138541961710444616036657209960360372207650338528193454198050336878910627167462302755881386513597196137062285517411844096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) = N3.frac (-13864041787803282920094710469790762444349489722726939605235653089377434529172437201734102558082566214685013005278340987465995106343977036290525239198749105515825) (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041143600351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13864041787803282920094710469790762444349489722726939605235653089377434529172437201734102558082566214685013005278340987465995106343977036290525239198749105515825 : Int) * 1041143600351 + (1 : Int) * 254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464) * (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 : Int) = (-13864041787559157346168599124813434614576384700847903553054690174723176501917844833287977795176886570507753632489519939606806636024229038793648757856536683539761 : Int) * 254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 * 1041143600351 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogUp - q11EdgeS002G032082F01LogDown) / q11EdgeS002G032082F01LogDown)) = N3.frac (-13864041787559157346168599124813434614576384700847903553054690174723176501917844833287977795176886570507753632489519939606806636024229038793648757856536683539761) (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (121197595107643974379826592043495089486874686516293160793850393709368220607226687920263079149877746880203831373579008515248648781261689978297957387921784832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13864041787559157346168599124813434614576384700847903553054690174723176501917844833287977795176886570507753632489519939606806636024229038793648757856536683539761 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464) * (121197595107643974379826592043495089486874686516293160793850393709368220607226687920263079149877746880203831373579008515248648781261689978297957387921784832000000000000000000000 : Int) = (329420195070847886880625146828759475303555445515424271931949521551892670789193969716778113781753488256012622718286072578327652047220188262144047088451661657937812465864984637979 : Int) * 254169778975185776158602097157199813907578222577017234745144940868388982582886663025355556965324416625313225372763964865770734288920515661367517931994946903998464 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogUp - q11EdgeS002G032082F01LogDown) / q11EdgeS002G032082F01LogDown)) + ((q11EdgeS002G032082F01LogK : Rat) * L2.hi)) = N3.frac (329420195070847886880625146828759475303555445515424271931949521551892670789193969716778113781753488256012622718286072578327652047220188262144047088451661657937812465864984637979) (121197595107643974379826592043495089486874686516293160793850393709368220607226687920263079149877746880203831373579008515248648781261689978297957387921784832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (363592785322931923139479776130485268460624059548879482381551181128104661821680063760789237449633240640611494120737025545745946343785069934893872163765354496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2988519158179 : Int) * 363592785322931923139479776130485268460624059548879482381551181128104661821680063760789237449633240640611494120737025545745946343785069934893872163765354496000000000000000000000 ≤ (988260585212194436198972760357057794920792630245518994231698093960960847201844766707967485110349885273961765880656955106418349808814029011195368201442186157122586083439404214703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275881305219486597799366504764856217384202687982127882446160998771569511283405650540572110892559822332123490304701481594631299826629842157689127102435898193143884767730522390528 rfl
  have hInt115 : (988260585212194436198972760357057794920792630245518994231698093960960847201844766707967485110349885273961765880656955106418349808814029011195368201442186157122586083439404214703 : Int) * 1099511627776 < ((2988519158179 : Int)+1) * 363592785322931923139479776130485268460624059548879482381551181128104661821680063760789237449633240640611494120737025545745946343785069934893872163765354496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87711480103445325340113271365629051076421371566751599935390182356535150538274413220217126557073418308488003816035543951114646517155227777204745061329456302856115232269477609471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogK : Rat) * L2.lo))) = N3.frac (2988519158179) 1099511627776 := root129_rdn_cert (2988519158179 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (121197595107643974379826592043495089486874686516293160793850393709368220607226687920263079149877746880203831373579008515248648781261689978297957387921784832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2988519158181 : Int)-1) * 121197595107643974379826592043495089486874686516293160793850393709368220607226687920263079149877746880203831373579008515248648781261689978297957387921784832000000000000000000000 < (329420195070847886880625146828759475303555445515424271931949521551892670789193969716778113781753488256012622718286072578327652047220188262144047088451661657937812465864984637979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98754951857215757964104243517413312109186797428327613403221884317118386403761317259362923592662780806665919717170413152539319772015731846355855199478369963833695145524360904703 rfl
  have hInt119 : (329420195070847886880625146828759475303555445515424271931949521551892670789193969716778113781753488256012622718286072578327652047220188262144047088451661657937812465864984637979 : Int) * 1099511627776 ≤ (2988519158181 : Int) * 121197595107643974379826592043495089486874686516293160793850393709368220607226687920263079149877746880203831373579008515248648781261689978297957387921784832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22442643250428216415722348526081777377687889087965547390628509392249834203465370660900155557214966073537911656408595362709329009245958131942102188443414868166304854475639095296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogUp - q11EdgeS002G032082F01LogDown) / q11EdgeS002G032082F01LogDown)) + ((q11EdgeS002G032082F01LogK : Rat) * L2.hi))) = N3.frac (2988519158181) 1099511627776 := root129_rup_cert (2988519158181 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082F01LogPositive.lo = N3.frac (2988519158179) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G032082F01LogPositive.hi = N3.frac (2988519158181) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2988519158179 : Int) * 1099511627776 = (2988519158179 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogK : Rat) * L2.lo))) = q11EdgeS002G032082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2988519158181 : Int) * 1099511627776 = (2988519158181 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082F01LogY * q11EdgeS002G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F01LogY) * q11EdgeS002G032082F01LogP6) / ((1 : Rat) - (q11EdgeS002G032082F01LogY ^ 2))))) + ((q11EdgeS002G032082F01LogUp - q11EdgeS002G032082F01LogDown) / q11EdgeS002G032082F01LogDown)) + ((q11EdgeS002G032082F01LogK : Rat) * L2.hi))) = q11EdgeS002G032082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082F01LogValue : QI := ⟨((2988519158179 : Rat) / 1099511627776), ((2988519158181 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082F01LogValue_exact : logI q11EdgeS002G032082F01LogArgument = q11EdgeS002G032082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082F01LogArgument q11EdgeS002G032082F01LogK q11EdgeS002G032082F01LogPositive q11EdgeS002G032082F01LogValue q11EdgeS002G032082F01LogK_exact q11EdgeS002G032082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01LogArgument = N3.frac (384455240353203811109557999425453593235758681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (384455240353203811109557999425453593235758681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384455240353203811109557999425453593235758680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F01LogPositive.lo = N3.frac (2988519158179) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G032082F01LogPositive.hi = N3.frac (2988519158181) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G032082F01LogValue.lo = N3.frac (2988519158179) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G032082F01LogValue.hi = N3.frac (2988519158181) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2988519158179 : Int) * 1099511627776 = (2988519158179 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G032082F01LogPositive.lo = q11EdgeS002G032082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2988519158181 : Int) * 1099511627776 = (2988519158181 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G032082F01LogPositive.hi = q11EdgeS002G032082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082F01AtanMagnitude : Rat := ((19582499109854898213541 : Rat) / 990438774350000000000)
def q11EdgeS002G032082F01AtanReduced : Rat := ((990438774350000000000 : Rat) / 19582499109854898213541)
def q11EdgeS002G032082F01AtanRatio : Rat := ((990438774350000000000 : Rat) / 19582499109854898213541)
def q11EdgeS002G032082F01AtanDown : Rat := ((55610825915 : Rat) / 1099511627776)
def q11EdgeS002G032082F01AtanUp : Rat := ((13902706479 : Rat) / 274877906944)
def q11EdgeS002G032082F01AtanIndex : Nat := 0
theorem q11EdgeS002G032082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082F01AtanArgument = q11EdgeS002G032082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082F01AtanArgument = N3.frac (19582499109854898213541) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (19582499109854898213541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19582499109854898213541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082F01AtanMagnitude = N3.frac (19582499109854898213541) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19582499109854898213541 : Int) * 990438774350000000000 = (19582499109854898213541 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082F01AtanArgument = q11EdgeS002G032082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082F01AtanMagnitude = q11EdgeS002G032082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G032082F01AtanMagnitude = N3.frac (19582499109854898213541) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (19582499109854898213541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18592060335504898213540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (19582499109854898213541 : Int) = (990438774350000000000 : Int) * 1 * (19582499109854898213541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082F01AtanMagnitude) = N3.frac (990438774350000000000) (19582499109854898213541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082F01AtanReduced = N3.frac (990438774350000000000) (19582499109854898213541) := rfl
  have hInt14 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 19582499109854898213541 = (990438774350000000000 : Int) * 19582499109854898213541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082F01AtanMagnitude) = q11EdgeS002G032082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082F01AtanIndex_exact : atIdx q11EdgeS002G032082F01AtanReduced = q11EdgeS002G032082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G032082F01AtanReduced = N3.frac (990438774350000000000) (19582499109854898213541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19582499109854898213541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19582499109854898213540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 19582499109854898213541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11658988915054898213540 rfl
  have hBridge13 : q11EdgeS002G032082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082F01AtanIndex]
theorem q11EdgeS002G032082F01AtanRatio_exact : (q11EdgeS002G032082F01AtanReduced - (q11EdgeS002G032082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082F01AtanReduced * ((q11EdgeS002G032082F01AtanIndex : Rat) / 4)) = q11EdgeS002G032082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G032082F01AtanReduced = N3.frac (990438774350000000000) (19582499109854898213541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 19582499109854898213541) * (19582499109854898213541 : Int) = (990438774350000000000 : Int) * 19582499109854898213541 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082F01AtanReduced - ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (19582499109854898213541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19582499109854898213541 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082F01AtanReduced * ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082F01AtanReduced * ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (19582499109854898213541 : Int) = (990438774350000000000 : Int) * 19582499109854898213541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F01AtanReduced - ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F01AtanReduced * ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (19582499109854898213541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082F01AtanRatio = N3.frac (990438774350000000000) (19582499109854898213541) := rfl
  have hInt35 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19582499109854898213541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 19582499109854898213541 = (990438774350000000000 : Int) * 19582499109854898213541 := rfl
  have hBridge38 : ((q11EdgeS002G032082F01AtanReduced - ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F01AtanReduced * ((q11EdgeS002G032082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082F01AtanDown_exact : rdn q11EdgeS002G032082F01AtanRatio = q11EdgeS002G032082F01AtanDown := by
  have hBridge1 : q11EdgeS002G032082F01AtanRatio = N3.frac (990438774350000000000) (19582499109854898213541) := rfl
  have hInt2 : 0 < (19582499109854898213541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55610825915 : Int) * 19582499109854898213541 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19251650882326953284985 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((55610825915 : Int)+1) * 19582499109854898213541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330848227527944928555 rfl
  have hBridge5 : (rdn q11EdgeS002G032082F01AtanRatio) = N3.frac (55610825915) 1099511627776 := root129_rdn_cert (55610825915 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55610825915 : Int) * 1099511627776 = (55610825915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082F01AtanRatio) = q11EdgeS002G032082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082F01AtanUp_exact : rup q11EdgeS002G032082F01AtanRatio = q11EdgeS002G032082F01AtanUp := by
  have hBridge1 : q11EdgeS002G032082F01AtanRatio = N3.frac (990438774350000000000) (19582499109854898213541) := rfl
  have hInt2 : 0 < (19582499109854898213541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55610825916 : Int)-1) * 19582499109854898213541 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19251650882326953284984 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (55610825916 : Int) * 19582499109854898213541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330848227527944928556 rfl
  have hBridge5 : (rup q11EdgeS002G032082F01AtanRatio) = N3.frac (55610825916) 1099511627776 := root129_rup_cert (55610825916 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F01AtanUp = N3.frac (13902706479) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55610825916 : Int) * 274877906944 = (13902706479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082F01AtanRatio) = q11EdgeS002G032082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082F01AtanH0 : Rat := ((1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G032082F01AtanH1 : Rat := ((492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G032082F01AtanH2 : Rat := ((1222192163277996552338221450056983093336280594741215067615076580228560790893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G032082F01AtanH3 : Rat := ((144401386232479075879224958901512739339606709870799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G032082F01AtanH4 : Rat := ((13270350940130385001482911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F01AtanP1 : Rat := ((3092563958948435587225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082F01AtanP2 : Rat := ((9563951840186821191972730536214830583200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082F01AtanP3 : Rat := ((29577132766080331484624672486058729948983975131005523991862015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082F01AtanP4 : Rat := ((91469174801412883365472081041082143019521432374718322541626775283048320660469000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082F01AtanP5 : Rat := ((282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082F01AtanP6 : Rat := ((874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082F01AtanH6_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 6 0 = q11EdgeS002G032082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082F01AtanH5_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 5 1 = q11EdgeS002G032082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3092563958948435587225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH6)) = q11EdgeS002G032082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F01AtanDown ^ 2) 5 0 q11EdgeS002G032082F01AtanH6 q11EdgeS002G032082F01AtanH5 q11EdgeS002G032082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_26b39f5dcd69ae72 : q11EdgeS002G032082F01AtanH4 = N3.frac (13270350940130385001482911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanH4_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 4 2 = q11EdgeS002G032082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH4 = N3.frac (13270350940130385001482911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_26b39f5dcd69ae72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3092563958948435587225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3092563958948435587225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH5) = N3.frac (-3092563958948435587225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3092563958948435587225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270350940130385001482911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH5)) = N3.frac (13270350940130385001482911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270350940130385001482911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270350940130385001482911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH5)) = q11EdgeS002G032082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F01AtanDown ^ 2) 4 1 q11EdgeS002G032082F01AtanH5 q11EdgeS002G032082F01AtanH4 q11EdgeS002G032082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b5b02d60c51a45e : q11EdgeS002G032082F01AtanH3 = N3.frac (144401386232479075879224958901512739339606709870799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanH3_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 3 3 = q11EdgeS002G032082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH3 = N3.frac (144401386232479075879224958901512739339606709870799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b5b02d60c51a45e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F01AtanH4 = N3.frac (13270350940130385001482911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_26b39f5dcd69ae72
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3092563958948435587225 : Int) * (13270350940130385001482911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41039409040044717562834219628468515190087411975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH4) = N3.frac (-41039409040044717562834219628468515190087411975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41039409040044717562834219628468515190087411975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144401386232479075879224958901512739339606709870799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH4)) = N3.frac (144401386232479075879224958901512739339606709870799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144401386232479075879224958901512739339606709870799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144401386232479075879224958901512739339606709870799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH4)) = q11EdgeS002G032082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F01AtanDown ^ 2) 3 2 q11EdgeS002G032082F01AtanH4 q11EdgeS002G032082F01AtanH3 q11EdgeS002G032082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ebfa1d8f937b9da : q11EdgeS002G032082F01AtanH2 = N3.frac (1222192163277996552338221450056983093336280594741215067615076580228560790893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanH2_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 2 4 = q11EdgeS002G032082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH2 = N3.frac (1222192163277996552338221450056983093336280594741215067615076580228560790893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ebfa1d8f937b9da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F01AtanH3 = N3.frac (144401386232479075879224958901512739339606709870799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b5b02d60c51a45e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3092563958948435587225 : Int) * (144401386232479075879224958901512739339606709870799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-446570522684757612600743591571887626433149158717774072639303453444942775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH3) = N3.frac (-446570522684757612600743591571887626433149158717774072639303453444942775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-446570522684757612600743591571887626433149158717774072639303453444942775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222192163277996552338221450056983093336280594741215067615076580228560790893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH3)) = N3.frac (1222192163277996552338221450056983093336280594741215067615076580228560790893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222192163277996552338221450056983093336280594741215067615076580228560790893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222192163277996552338221450056983093336280594741215067615076580228560790893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH3)) = q11EdgeS002G032082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F01AtanDown ^ 2) 2 3 q11EdgeS002G032082F01AtanH3 q11EdgeS002G032082F01AtanH2 q11EdgeS002G032082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0354cda677056f1b : q11EdgeS002G032082F01AtanH1 = N3.frac (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanH1_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 1 5 = q11EdgeS002G032082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH1 = N3.frac (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0354cda677056f1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F01AtanH2 = N3.frac (1222192163277996552338221450056983093336280594741215067615076580228560790893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ebfa1d8f937b9da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3092563958948435587225 : Int) * (1222192163277996552338221450056983093336280594741215067615076580228560790893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-755941487012550762857960804661429893692803422182355665100735081797653148152017262584242577428385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH2) = N3.frac (-755941487012550762857960804661429893692803422182355665100735081797653148152017262584242577428385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-755941487012550762857960804661429893692803422182355665100735081797653148152017262584242577428385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH2)) = N3.frac (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH2)) = q11EdgeS002G032082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F01AtanDown ^ 2) 1 4 q11EdgeS002G032082F01AtanH2 q11EdgeS002G032082F01AtanH1 q11EdgeS002G032082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fdeafb4a41849e78 : q11EdgeS002G032082F01AtanH0 = N3.frac (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanH0_exact : hsum (-q11EdgeS002G032082F01AtanDown ^ 2) 0 6 = q11EdgeS002G032082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge8 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (-3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F01AtanH0 = N3.frac (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdeafb4a41849e78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F01AtanH1 = N3.frac (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0354cda677056f1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3092563958948435587225 : Int) * (492657063810717678270392053320505108579531941242204434192665876325135103507175949792719999504920671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1523573479662385117548316560067676230569943831784655943959715675556618239787540473615673020197751020544226963876926027975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH1) = N3.frac (-1523573479662385117548316560067676230569943831784655943959715675556618239787540473615673020197751020544226963876926027975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1523573479662385117548316560067676230569943831784655943959715675556618239787540473615673020197751020544226963876926027975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH1)) = N3.frac (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F01AtanDown ^ 2)) * q11EdgeS002G032082F01AtanH1)) = q11EdgeS002G032082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F01AtanDown ^ 2) 0 5 q11EdgeS002G032082F01AtanH1 q11EdgeS002G032082F01AtanH0 q11EdgeS002G032082F01AtanH1_exact hBridge33
theorem q11EdgeS002G032082F01AtanP0_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ef7097a880beeb1 : q11EdgeS002G032082F01AtanP1 = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanP1_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP1 = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ef7097a880beeb1
  have hBridge2 : q11EdgeS002G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge10 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3092563958948435587225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01AtanP0 * (q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3092563958948435587225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3092563958948435587225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F01AtanP0 * (q11EdgeS002G032082F01AtanDown ^ 2)) = q11EdgeS002G032082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01AtanDown ^ 2) 0 q11EdgeS002G032082F01AtanP0 q11EdgeS002G032082F01AtanP1 q11EdgeS002G032082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2bbc0f0100b43f9f : q11EdgeS002G032082F01AtanP2 = N3.frac (9563951840186821191972730536214830583200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanP2_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP2 = N3.frac (9563951840186821191972730536214830583200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bbc0f0100b43f9f
  have hBridge2 : q11EdgeS002G032082F01AtanP1 = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ef7097a880beeb1
  have hBridge3 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge10 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3092563958948435587225 : Int) * (3092563958948435587225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9563951840186821191972730536214830583200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01AtanP1 * (q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (9563951840186821191972730536214830583200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9563951840186821191972730536214830583200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9563951840186821191972730536214830583200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F01AtanP1 * (q11EdgeS002G032082F01AtanDown ^ 2)) = q11EdgeS002G032082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01AtanDown ^ 2) 1 q11EdgeS002G032082F01AtanP1 q11EdgeS002G032082F01AtanP2 q11EdgeS002G032082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1927780db843f05d : q11EdgeS002G032082F01AtanP3 = N3.frac (29577132766080331484624672486058729948983975131005523991862015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanP3_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP3 = N3.frac (29577132766080331484624672486058729948983975131005523991862015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1927780db843f05d
  have hBridge2 : q11EdgeS002G032082F01AtanP2 = N3.frac (9563951840186821191972730536214830583200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bbc0f0100b43f9f
  have hBridge3 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge10 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9563951840186821191972730536214830583200625 : Int) * (3092563958948435587225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29577132766080331484624672486058729948983975131005523991862015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01AtanP2 * (q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (29577132766080331484624672486058729948983975131005523991862015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29577132766080331484624672486058729948983975131005523991862015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29577132766080331484624672486058729948983975131005523991862015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F01AtanP2 * (q11EdgeS002G032082F01AtanDown ^ 2)) = q11EdgeS002G032082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01AtanDown ^ 2) 2 q11EdgeS002G032082F01AtanP2 q11EdgeS002G032082F01AtanP3 q11EdgeS002G032082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98457ba8186c8a2e : q11EdgeS002G032082F01AtanP4 = N3.frac (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanP4_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP4 = N3.frac (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98457ba8186c8a2e
  have hBridge2 : q11EdgeS002G032082F01AtanP3 = N3.frac (29577132766080331484624672486058729948983975131005523991862015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1927780db843f05d
  have hBridge3 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge10 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29577132766080331484624672486058729948983975131005523991862015625 : Int) * (3092563958948435587225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01AtanP3 * (q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F01AtanP3 * (q11EdgeS002G032082F01AtanDown ^ 2)) = q11EdgeS002G032082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01AtanDown ^ 2) 3 q11EdgeS002G032082F01AtanP3 q11EdgeS002G032082F01AtanP4 q11EdgeS002G032082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e51b194fdc74dff6 : q11EdgeS002G032082F01AtanP5 = N3.frac (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanP5_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP5 = N3.frac (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e51b194fdc74dff6
  have hBridge2 : q11EdgeS002G032082F01AtanP4 = N3.frac (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98457ba8186c8a2e
  have hBridge3 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge10 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91469174801412883365472081041082143019521432374718322541626775283048320660469000390625 : Int) * (3092563958948435587225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01AtanP4 * (q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F01AtanP4 * (q11EdgeS002G032082F01AtanDown ^ 2)) = q11EdgeS002G032082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01AtanDown ^ 2) 4 q11EdgeS002G032082F01AtanP4 q11EdgeS002G032082F01AtanP5 q11EdgeS002G032082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d8caaa2ed10b355d : q11EdgeS002G032082F01AtanP6 = N3.frac (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanP6_exact : (q11EdgeS002G032082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G032082F01AtanP6 = N3.frac (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d8caaa2ed10b355d
  have hBridge2 : q11EdgeS002G032082F01AtanP5 = N3.frac (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e51b194fdc74dff6
  have hBridge3 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55610825915 : Int) * (55610825915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3092563958948435587225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F01AtanDown ^ 2) = (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanDown) := pow_two q11EdgeS002G032082F01AtanDown
  have hBridge10 : (q11EdgeS002G032082F01AtanDown ^ 2) = N3.frac (3092563958948435587225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (282874273345603911088680900277317700291114803834769479047243018411855229969354235577996812323141176259765625 : Int) * (3092563958948435587225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F01AtanP5 * (q11EdgeS002G032082F01AtanDown ^ 2)) = N3.frac (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F01AtanP5 * (q11EdgeS002G032082F01AtanDown ^ 2)) = q11EdgeS002G032082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F01AtanDown ^ 2) 5 q11EdgeS002G032082F01AtanP5 q11EdgeS002G032082F01AtanP6 q11EdgeS002G032082F01AtanP5_exact hBridge19
def q11EdgeS002G032082F01AtanSeries : QI := ⟨((1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Rat) / (9009 * 2 ^ 520)), ((1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G032082F01AtanShifted : QI := ⟨((1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Rat) / (9009 * 2 ^ 520)), ((1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G032082F01AtanPositive : QI := ⟨((4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G032082F01AtanValue : QI := ⟨((835772673565 : Rat) / 549755813888), ((417886336783 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_767d36df03664722 : q11EdgeS002G032082F01AtanSeries.lo = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7d5124e2cd7acea : q11EdgeS002G032082F01AtanSeries.hi = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanSeries_exact : atser q11EdgeS002G032082F01AtanRatio = q11EdgeS002G032082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082F01AtanRatio q11EdgeS002G032082F01AtanDown q11EdgeS002G032082F01AtanUp q11EdgeS002G032082F01AtanH0 q11EdgeS002G032082F01AtanP6 q11EdgeS002G032082F01AtanSeries
    q11EdgeS002G032082F01AtanDown_exact q11EdgeS002G032082F01AtanUp_exact q11EdgeS002G032082F01AtanH0_exact q11EdgeS002G032082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01AtanDown = N3.frac (55610825915) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082F01AtanUp = N3.frac (13902706479) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G032082F01AtanH0 = N3.frac (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdeafb4a41849e78
  have hBridge7 : q11EdgeS002G032082F01AtanP6 = N3.frac (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d8caaa2ed10b355d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55610825915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55610825915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (55610825915 : Int) * (1787975592034565267514003669638019552679916170598867238447687218407112183817883407404728556802937766164536671213237086881593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (99430799388903269754426662896911076409448989879967047293511128737208499252171794232951381720197361074755026069472919482193998540882595 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanH0) = N3.frac (99430799388903269754426662896911076409448989879967047293511128737208499252171794232951381720197361074755026069472919482193998540882595) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55610825915 : Int) * (874806782662342760728074104746274683540907228403138300564860210740313149801755755420826142803895045031552935364851789687744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) = N3.frac (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) / (13 : Rat)) = N3.frac (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((99430799388903269754426662896911076409448989879967047293511128737208499252171794232951381720197361074755026069472919482193998540882595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanH0) - ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) / (13 : Rat))) = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((99430799388903269754426662896911076409448989879967047293511128737208499252171794232951381720197361074755026069472919482193998540882595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (48648727699896783492909427692264556671165107659892067472381387345789767846210756076056880192948337333180775970682019886101331613358154296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1562657988400179549603095219539745498692364250178476871182083598265546400545114482472817972480760891043797810409429305514411971803108305379656921279827814021735 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanH0) + ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) / (13 : Rat))) = N3.frac (1562657988400179549603095219539745498692364250178476871182083598265546400545114482472817972480760891043797810409429305514411971803108305379656921279827814021735) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13902706479 : Int) * 1099511627776 - (55610825915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082F01AtanUp - q11EdgeS002G032082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1562657988400179549603095219539745498692364250178476871182083598265546400545114482472817972480760891043797810409429305514411971803108305379656921279827814021735 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanH0) + ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F01AtanUp - q11EdgeS002G032082F01AtanDown)) = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082F01AtanSeries.lo = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767d36df03664722
  have hBridge52 : q11EdgeS002G032082F01AtanSeries.hi = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7d5124e2cd7acea
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanH0) - ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) / (13 : Rat))) = q11EdgeS002G032082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanH0) + ((q11EdgeS002G032082F01AtanDown * q11EdgeS002G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F01AtanUp - q11EdgeS002G032082F01AtanDown)) = q11EdgeS002G032082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e1f2e87906f15fc : q11EdgeS002G032082F01AtanShifted.lo = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_497550a9f7019bab : q11EdgeS002G032082F01AtanShifted.hi = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanShifted_exact : atanS q11EdgeS002G032082F01AtanReduced = q11EdgeS002G032082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082F01AtanReduced q11EdgeS002G032082F01AtanRatio q11EdgeS002G032082F01AtanIndex q11EdgeS002G032082F01AtanSeries q11EdgeS002G032082F01AtanShifted
    q11EdgeS002G032082F01AtanIndex_exact q11EdgeS002G032082F01AtanRatio_exact q11EdgeS002G032082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01AtanSeries.lo = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767d36df03664722
  have hBridge5 : q11EdgeS002G032082F01AtanSeries.hi = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7d5124e2cd7acea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082F01AtanSeries.lo) = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082F01AtanSeries.hi) = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082F01AtanShifted.lo = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1f2e87906f15fc
  have hBridge17 : q11EdgeS002G032082F01AtanShifted.hi = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497550a9f7019bab
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082F01AtanSeries.lo) = q11EdgeS002G032082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082F01AtanSeries.hi) = q11EdgeS002G032082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_27705f830d92ad90 : q11EdgeS002G032082F01AtanPositive.lo = N3.frac (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8432737d7907d7d9 : q11EdgeS002G032082F01AtanPositive.hi = N3.frac (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F01AtanPositive_exact : atanP q11EdgeS002G032082F01AtanMagnitude = q11EdgeS002G032082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082F01AtanMagnitude q11EdgeS002G032082F01AtanReduced q11EdgeS002G032082F01AtanShifted q11EdgeS002G032082F01AtanPositive
    q11EdgeS002G032082F01AtanReduced_exact q11EdgeS002G032082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01AtanMagnitude = N3.frac (19582499109854898213541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (19582499109854898213541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18592060335504898213540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082F01AtanShifted.lo = N3.frac (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1f2e87906f15fc
  have hBridge24 : q11EdgeS002G032082F01AtanShifted.hi = N3.frac (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497550a9f7019bab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1562657988428303382292891993552262308135570885426965991849352323363636545594379456467845240952424728726296809577608186336884724068773396192551629442152182217319 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F01AtanShifted.hi) = N3.frac (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1562657988400179482175958627482803577519897468699801324947244381655140883824511621208199737632652969628961862983033761725856476437828743243211305165425958552985 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F01AtanShifted.lo) = N3.frac (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082F01AtanPositive.lo = N3.frac (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27705f830d92ad90
  have hBridge46 : q11EdgeS002G032082F01AtanPositive.hi = N3.frac (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8432737d7907d7d9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F01AtanShifted.hi) = q11EdgeS002G032082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F01AtanShifted.lo) = q11EdgeS002G032082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082F01AtanValue_exact : atanI q11EdgeS002G032082F01AtanArgument = q11EdgeS002G032082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082F01AtanArgument q11EdgeS002G032082F01AtanMagnitude q11EdgeS002G032082F01AtanPositive q11EdgeS002G032082F01AtanValue
    q11EdgeS002G032082F01AtanMagnitude_exact q11EdgeS002G032082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01AtanArgument = N3.frac (19582499109854898213541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (19582499109854898213541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19582499109854898213541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F01AtanPositive.lo = N3.frac (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27705f830d92ad90
  have hBridge10 : q11EdgeS002G032082F01AtanPositive.hi = N3.frac (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8432737d7907d7d9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671545347130 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 387391106549641863025567712502033717955744738678286810016535718930427404150511954037324095688998920632384664011338408575720680022756506987931060053861873600112748749737951232 rfl
  have hInt13 : (4483247916802986590899827872306147937451448726575470128333866706712960802511060331697807115505055373212689444486374037390872602042296856608833967225107584488208645475970218057 : Int) * 1099511627776 < ((1671545347130 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2561606492103992347669314885369950358276228080601910258828961474587379533030459352457013930487408134544849149719180459396483146399431643613812610451406964799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G032082F01AtanPositive.lo) = N3.frac (1671545347130) 1099511627776 := root129_rdn_cert (1671545347130 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671545347132 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 387398193009645528311423391132143069831317922175403985176580008054596770955362882154058965718995777934379129199630112949014792367309650823014318413172958905878453218101428223 rfl
  have hInt17 : (4483247916805668695036442268532053392842507960953757953502291198428961670149930059644961341776479234480853630592233034242364950122384449742234064523867983522194040769414530999 : Int) * 1099511627776 ≤ (1671545347132 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2561599405643988682383459206739841006400654897104793083668917185463210166225608424340279060457411277242854684530888755023189034054878499778729352092095879494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G032082F01AtanPositive.hi) = N3.frac (1671545347132) 1099511627776 := root129_rup_cert (1671545347132 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082F01AtanValue.lo = N3.frac (835772673565) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G032082F01AtanValue.hi = N3.frac (417886336783) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671545347130 : Int) * 549755813888 = (835772673565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082F01AtanPositive.lo) = q11EdgeS002G032082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671545347132 : Int) * 274877906944 = (417886336783 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082F01AtanPositive.hi) = q11EdgeS002G032082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082F01 : EV := ⟨⟨((931600808971 : Rat) / 549755813888), ((465800404487 : Rat) / 274877906944)⟩, ⟨((2988519158179 : Rat) / 2199023255552), ((2988519158181 : Rat) / 2199023255552)⟩, ⟨((835772673565 : Rat) / 549755813888), ((417886336783 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G032082F01AtU_exact : edge q11EdgeS002G032082F01U q11EdgeS002G032082Y = q11EdgeS002G032082F01 := by
  refine q11Edge082_exact q11EdgeS002G032082F01U q11EdgeS002G032082Y q11EdgeS002G032082F01LogArgument q11EdgeS002G032082F01AtanArgument q11EdgeS002G032082F01LogValue q11EdgeS002G032082F01AtanValue q11EdgeS002G032082F01
    q11EdgeS002G032082F01LogArgument_exact q11EdgeS002G032082F01AtanArgument_exact q11EdgeS002G032082F01LogValue_exact q11EdgeS002G032082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F01U = N3.frac (19582499109854898213541) (5037412290602236045000) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (5037412290602236045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5037412290602236044999 rfl
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (19582499109854898213541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19582499109854898213541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082F01LogValue.lo = N3.frac (2988519158179) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G032082F01LogValue.hi = N3.frac (2988519158181) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2988519158179 : Int) * (2199023255552 : Int) = (2988519158179 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) = N3.frac (2988519158179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2988519158181 : Int) * (2199023255552 : Int) = (2988519158181 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) = N3.frac (2988519158181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082F01AtanValue.lo = N3.frac (835772673565) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G032082F01AtanValue.hi = N3.frac (417886336783) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2988519158179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (789495902627 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) - (1 : Rat)) = N3.frac (789495902627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19582499109854898213541 : Int) * (789495902627 : Int) * (11077386774837786602366660771840000 : Int) = (15460302810427316896096761588872207 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) - (1 : Rat))) = N3.frac (15460302810427316896096761588872207) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (835772673565 : Int) * (4327104208921010391549476864 : Int) = (1293408847563970695402734375 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.lo) = N3.frac (1293408847563970695402734375) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15460302810427316896096761588872207 : Int) * 4327104208921010391549476864 + (1293408847563970695402734375 : Int) * 11077386774837786602366660771840000) * (11077386774837786602366660771840000 : Int) = (18771429460191081876327761588872207 : Int) * 11077386774837786602366660771840000 * 4327104208921010391549476864 := rfl
  have hBridge57 : ((q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.lo)) = N3.frac (18771429460191081876327761588872207) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2988519158181 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (789495902629 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) - (1 : Rat)) = N3.frac (789495902629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19582499109854898213541 : Int) * (789495902629 : Int) * (11077386774837786602366660771840000 : Int) = (15460302810466481894316471385299289 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) - (1 : Rat))) = N3.frac (15460302810466481894316471385299289) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (417886336783 : Int) * (2163552104460505195774738432 : Int) = (646704423782759127993828125 : Int) * 1007482458120447209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.hi) = N3.frac (646704423782759127993828125) (2163552104460505195774738432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15460302810466481894316471385299289 : Int) * 2163552104460505195774738432 + (646704423782759127993828125 : Int) * 11077386774837786602366660771840000) * (11077386774837786602366660771840000 : Int) = (18771429460234208629644871385299289 : Int) * 11077386774837786602366660771840000 * 2163552104460505195774738432 := rfl
  have hBridge77 : ((q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.hi)) = N3.frac (18771429460234208629644871385299289) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11077386774837786602366660771840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1863201617942 : Int) * 11077386774837786602366660771840000 ≤ (18771429460191081876327761588872207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9980173711936109467177894262341632 rfl
  have hInt80 : (18771429460191081876327761588872207 : Int) * 1099511627776 < ((1863201617942 : Int)+1) * 11077386774837786602366660771840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097213062901677135188766509498367 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.lo))) = N3.frac (1863201617942) 1099511627776 := root129_rdn_cert (1863201617942 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11077386774837786602366660771840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1863201617948 : Int)-1) * 11077386774837786602366660771840000 < (18771429460234208629644871385299289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011606578136576236601509112971263 rfl
  have hInt84 : (18771429460234208629644871385299289 : Int) * 1099511627776 ≤ (1863201617948 : Int) * 11077386774837786602366660771840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9065780196701210365765151658868736 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.hi))) = N3.frac (1863201617948) 1099511627776 := root129_rup_cert (1863201617948 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082F01.g.lo = N3.frac (931600808971) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1863201617942 : Int) * 549755813888 = (931600808971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.lo))) = q11EdgeS002G032082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082F01.g.hi = N3.frac (465800404487) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1863201617948 : Int) * 274877906944 = (465800404487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F01AtanValue.hi))) = q11EdgeS002G032082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082F01.l.lo = N3.frac (2988519158179) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2988519158179 : Int) * 2199023255552 = (2988519158179 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.lo) = q11EdgeS002G032082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082F01.l.hi = N3.frac (2988519158181) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2988519158181 : Int) * 2199023255552 = (2988519158181 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F01LogValue.hi) = q11EdgeS002G032082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082F01.a.lo = N3.frac (835772673565) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835772673565 : Int) * 549755813888 = (835772673565 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G032082F01AtanValue.lo = q11EdgeS002G032082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082F01.a.hi = N3.frac (417886336783) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (417886336783 : Int) * 274877906944 = (417886336783 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G032082F01AtanValue.hi = q11EdgeS002G032082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082F01_exact : edge (q11EdgeS002G032082X + frequencyEdge 1) q11EdgeS002G032082Y = q11EdgeS002G032082F01 := by
  rw [q11EdgeS002G032082F01U_exact]
  exact q11EdgeS002G032082F01AtU_exact

end Li2Lean.P0.Q11Data
end
